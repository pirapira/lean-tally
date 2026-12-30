import Tally
open Tally

/-! The checker must reject wrong traces, tables and hints, which the tactic would never build. -/

/-- a column with 63 bits per number, and one spare bit -/
def col (xs : List Nat) (v : Nat := 63) : Nat := xs.foldr (fun x r => x + 2^(v+1) * r) 0
/-- the same with 15 bits per number -/
def col15 (xs : List Nat) : Nat := col xs 15
macro "kernel_true" : tactic => `(tactic| exact (by decide +kernel))

/-! ## Loops -/

-- `sum b a = if b = 0 then a else sum (b - 1) (a + b)`, and its trace for `sum 3 0`
def T : Code Nat := .ite (.eq (.reg 0) (.const 0)) (.gate 0 (.out fun s => s.getD 1 0))
  (.gate 1 (.leaf [.sub (.reg 0) (.const 1), .add (.reg 1) (.reg 0)]))
def sumCheck (Rs s0 s1 : List Nat) (n : Nat) : Bool := traceCheck [] 63 T [] Rs s0 s1 n
def good := [col [3,2,1,0], col [0,3,5,6]]
example : sumCheck good [3,0] [0,6] 3 = true := by kernel_true
example : sumCheck good [3,0] [0,7] 3 = false := by kernel_true                          -- wrong end
example : sumCheck [col [3,2,1,0], col [0,3,4,6]] [3,0] [0,6] 3 = false := by kernel_true  -- one step
example : sumCheck [col [3,2,1,0], col [1,4,6,7]] [3,0] [0,7] 3 = false := by kernel_true  -- start
example : sumCheck [col [3,2,1,0,0], col [0,3,5,6,6]] [3,0] [0,6] 4 = false := by kernel_true  -- runs on
example : sumCheck [col [3,2,1,0]] [3] [0] 3 = false := by kernel_true                   -- missing column
example : sumCheck [col [3,2,1,0], 0] [3,0] [0,0] 3 = false := by kernel_true            -- empty column
example : T.outV 63 [] [] [0,6] = some 6 := by kernel_true
example : T.outV 63 [] [] [0,6] ≠ some 7 := by kernel_true                               -- wrong result
example : T.outV 63 [] [] [1,5] = none := by kernel_true                                 -- stops early
-- with 3 bits per number, 7 is the largest one
example : traceCheck [] 3 T [] [col [3,2,1,0] 3, col [1,4,6,7] 3] [3,1] [0,7] 3 = true := by kernel_true
example : traceCheck [] 3 T [] [col [3,2,1,0] 3, col [2,5,7,8] 3] [3,2] [0,8] 3 = false := by kernel_true

/-! ## Operations: one step from `(x, y)` to `(x op y, y)` -/
def step (e : Exp) (h : Hint) (x y z : Nat) : Bool :=
  traceCheck (α := Nat) [h] 63 (.leaf [e, .reg 1]) [] [col [x, z], col [y, y]] [x, y] [z, y] 1
def quo := step (.div (.reg 0) (.reg 1) 0)
def rem := step (.mod (.reg 0) (.reg 1) 0)
def prod := step (.mul (.reg 0) (.reg 1) 0)
example : quo (.quot 14 false (.bits 3)) 100 7 14 = true := by kernel_true  -- right quotient
example : quo (.quot 14 true (.bits 4)) 100 7 14 = true := by kernel_true  -- the same with the factors exchanged
example : quo (.quot 14 false (.const 7)) 100 7 14 = true := by kernel_true  -- the same with a constant divisor
example : quo (.quot 13 false (.bits 3)) 100 7 13 = false := by kernel_true  -- quotient too small
example : quo (.quot 15 false (.bits 3)) 100 7 15 = false := by kernel_true  -- quotient too large
example : quo (.quot 14 false (.bits 2)) 100 7 14 = false := by kernel_true  -- divisor wider than claimed
example : quo (.quot 14 false (.const 6)) 100 7 14 = false := by kernel_true  -- wrong constant
example : quo (.quot 0 false (.bits 0)) 100 0 0 = true := by kernel_true  -- division by zero
example : quo (.quot 5 false (.bits 0)) 100 0 5 = false := by kernel_true  -- wrong quotient for division by zero
example : quo (.quot (14 + 2^64) false (.bits 3)) 100 7 14 = false := by kernel_true  -- quotient column too long
example : quo (.gate false) 100 7 14 = false := by kernel_true  -- no hint
example : rem (.quot 14 false (.bits 3)) 100 7 2 = true := by kernel_true  -- right remainder
example : rem (.quot 13 false (.bits 3)) 100 7 9 = false := by kernel_true  -- remainder not below the divisor
example : prod (.mul false (.bits 32)) 3037000499 3037000499 9223372030926249001 = true := by kernel_true  -- just below 2^63
example : prod (.mul false (.bits 32)) 4294967296 2147483648 9223372036854775808 = false := by kernel_true  -- 2^63
example : prod (.mul false (.bits 33)) 4294967296 4294967296 0 = false := by kernel_true  -- 2^64 wraps to 0
example : prod (.mul false (.bits 63)) 9223372036854775807 9223372036854775807 1 = false := by kernel_true  -- far too large
example : prod (.mul false (.const 9223372036854775807)) 2 9223372036854775807 18446744073709551614 = false := by kernel_true  -- too large, by a constant
example : prod (.mul false (.const 0)) 5 0 0 = true := by kernel_true
example : prod (.mul false (.const 0)) 5 3 0 = false := by kernel_true  -- wrong constant
-- bitwise operations, comparisons and selection have no hints, but wrong results
example : step (.land (.reg 0) (.reg 1)) (.gate false) 12 10 8 = true ∧ step (.land (.reg 0) (.reg 1)) (.gate false) 12 10 9 = false := by kernel_true
example : step (.lor (.reg 0) (.reg 1)) (.gate false) 12 10 14 = true ∧ step (.lor (.reg 0) (.reg 1)) (.gate false) 12 10 15 = false := by kernel_true
example : step (.xor (.reg 0) (.reg 1)) (.gate false) 12 10 6 = true ∧ step (.xor (.reg 0) (.reg 1)) (.gate false) 12 10 7 = false := by kernel_true
example : step (.divPow (.reg 0) 2) (.gate false) 14 0 3 = true ∧ step (.divPow (.reg 0) 2) (.gate false) 14 0 4 = false := by kernel_true
example : step (.modPow (.reg 0) 2) (.gate false) 14 0 2 = true ∧ step (.modPow (.reg 0) 2) (.gate false) 14 0 6 = false := by kernel_true
example : step (.sub (.reg 0) (.reg 1)) (.gate false) 3 5 0 = true ∧ step (.sub (.reg 0) (.reg 1)) (.gate false) 3 5 2 = false := by kernel_true
example : step (.le (.reg 0) (.reg 1)) (.gate false) 3 3 1 = true ∧ step (.le (.reg 0) (.reg 1)) (.gate false) 4 3 1 = false := by kernel_true
example : step (.eq (.reg 0) (.reg 1)) (.gate false) 3 3 1 = true ∧ step (.eq (.reg 0) (.reg 1)) (.gate false) 4 3 1 = false := by kernel_true
example : step (.sel (.reg 1) (.reg 0) (.const 9)) (.gate false) 4 1 4 = true ∧ step (.sel (.reg 1) (.reg 0) (.const 9)) (.gate false) 4 1 9 = false := by kernel_true

/-! A xorshift generator, `x ^= x <<< 13; x ^= x >>> 17; x ^= x <<< 5` on 32 bits, with registers `(n, x)` -/
def Xor : Code Nat := .ite (.eq (.reg 0) (.const 0)) (.gate 0 (.out fun s => s.getD 1 0)) (.gate 1
  (.letE (.xor (.reg 1) (.modPow (.mul (.reg 1) (.const (2^13)) 2) 32))
  (.letE (.xor (.reg 0) (.divPow (.reg 0) 17))
  (.leaf [.sub (.reg 2) (.const 1), .xor (.reg 0) (.modPow (.mul (.reg 0) (.const (2^5)) 3) 32)]))))
def xorshift (x : Nat) : Nat :=
  let x := x ^^^ ((x <<< 13) % 2^32); let x := x ^^^ (x >>> 17); x ^^^ ((x <<< 5) % 2^32)
def states : List Nat := (List.range 20).foldl (fun l _ => l ++ [xorshift (l.getLastD 0)]) [1]
/-- checks 20 steps, after `f` changed the values of `x` -/
def xorCheck (f : List Nat → List Nat) : Bool :=
  let xs := f states
  traceCheck [.gate false, .gate false, .mul false (.const (2^13)), .mul false (.const (2^5))] 63 Xor []
    [col ((List.range 21).map (20 - ·)), col xs] [20, xs.headD 0] [0, xs.getLastD 0] 20
example : states.take 3 = [1, 270369, 67634689] ∧ xorCheck id = true := by kernel_true
example : xorCheck (fun l => l.set 10 (l.getD 10 0 ^^^ 1)) = false := by kernel_true         -- one bit in one step
example : xorCheck (fun l => l.set 20 (l.getD 20 0 ^^^ 2^31)) = false := by kernel_true       -- one bit in the result
example : xorCheck (fun l => l.set 10 (l.getD 10 0 + 2^32)) = false := by kernel_true         -- not reduced to 32 bits
example : xorCheck (fun l => (l.set 10 (l.getD 11 0)).set 11 (l.getD 10 0)) = false := by kernel_true  -- two steps exchanged
example : xorCheck (fun l => l.map fun _ => 0) = true := by kernel_true                         -- the generator stays at 0

/-! ## Tables of facts: `tri n = if n = 0 then 0 else n + tri (n - 1)`, with rows `[time, n, tri n]` -/
def triBody : Code Unit := .ite (.eq (.reg 1) (.const 0)) (.gate 0 (.leaf [.const 0]))
  (.gate 1 (.site 0 3 2 (.same (.reg 1) (.sub (.reg 4) (.const 1)) (.leaf [.add (.reg 4) (.reg 2)]))))
/-- the marked lanes take a row from `s` lanes below -/
def facts (time n res : List Nat) (net : Net) : Bool :=
  factsCheck 15 [{ body := triBody, lead := 2, n := n.length, cols := [col15 time, col15 n, col15 res], imp := [0, 0, 0],
                   hints := [.gate false, .gate false, .net n.length net] }] []
def before1 : Net := [(col15 [0,1,1,1], 0, .lo 1)]
example : facts [1,2,3,4] [0,1,2,3] [0,1,3,6] before1 = true := by kernel_true
example : facts [1,2,3,4] [0,1,2,3] [0,1,3,7] before1 = false := by kernel_true  -- wrong last result
example : facts [1,2,3,4] [0,1,2,3] [0,1,4,7] before1 = false := by kernel_true  -- wrong result, which is used
example : facts [1,2,3,4] [0,1,2,3] [1,2,4,7] before1 = false := by kernel_true  -- wrong start
example : facts [1,2,3,4] [0,1,2,3] [0,1,3,6] [(col15 [0,1,1,0], 0, .lo 1)] = false := by kernel_true  -- looks at the wrong row
example : facts [1,2,3,4] [0,1,2,4] [0,1,3,7] before1 = false := by kernel_true  -- a row for `n - 1` is missing
example : facts [1,2,3,3] [0,1,2,3] [0,1,3,6] before1 = false := by kernel_true  -- uses a row of the same time
example : facts [4,3,2,1] [0,1,2,3] [0,1,3,6] before1 = false := by kernel_true  -- uses later rows
-- without the times, rows could justify each other: `loop n = loop (n - 1)`, with truncated subtraction at 0
def selfBody : Code Unit := .site 0 3 0 (.same (.reg 1) (.sub (.reg 4) (.const 1)) (.leaf [.reg 2]))
example : factsCheck 15 [{ body := selfBody, lead := 2, n := 1, cols := [1, 0, 77], imp := [0, 0, 0], hints := [.net 1 []] }] [] = false := by kernel_true
-- time 0 marks rows that are not there
example : facts [0] [0] [5] [] = false := by kernel_true
example : factsCheck 15 [{ body := selfBody, lead := 2, n := 1, cols := [1, 1, 77], imp := [0, 0, 77], hints := [.net 2 [(1, 0, .hi 1)]] }] [] = false := by kernel_true

-- `gcd a b = if a = 0 then b else gcd (b % a) a`, with rows `[time, a, b, gcd a b]` for `gcd 12 18`
def gcdBody : Code Unit := .ite (.eq (.reg 1) (.const 0)) (.gate 0 (.leaf [.reg 2]))
  (.gate 1 (.site 0 4 2 (.same (.reg 1) (.mod (.reg 6) (.reg 5) 3) (.same (.reg 2) (.reg 5) (.leaf [.reg 3])))))
def gcdFacts (a b g q : List Nat) : Bool :=
  factsCheck 15 [{ body := gcdBody, lead := 3, n := 3, cols := [col15 [1,2,3], col15 a, col15 b, col15 g], imp := [0, 0, 0, 0],
                   hints := [.gate false, .gate false, .net 3 [(col15 [0,1,1], 0, .lo 1)], .quot (col15 q) false (.bits 4)] }] []
example : gcdFacts [0,6,12] [6,12,18] [6,6,6] [0,2,1] = true := by kernel_true
example : gcdFacts [0,6,12] [6,12,18] [6,6,3] [0,2,1] = false := by kernel_true  -- a divisor, but not the greatest
example : gcdFacts [0,6,12] [6,12,18] [3,3,3] [0,2,1] = false := by kernel_true
example : gcdFacts [0,6,12] [6,12,18] [6,6,6] [0,2,0] = false := by kernel_true  -- wrong quotient

/-! ## The heap: lists, with cells `[code, head, tail]`. The code is `64 * position + 1`, and 0 is the empty list. -/
def heap (code head tail : List Nat) : Bool := heapCheck 15 code.length 6 [col15 code, col15 head, col15 tail]
  (.assert (.eq (.modPow (.reg 0) 6) (.const 1)) (.assert (.le (.add (.reg 2) (.const 1)) (.reg 0)) (.leaf [])))
example : heap [65, 129] [5, 4] [0, 65] = true := by kernel_true
example : heap [65, 65] [5, 4] [0, 0] = false := by kernel_true  -- two cells with the same code
example : heap [129, 65] [5, 4] [0, 0] = false := by kernel_true  -- codes in the wrong order
example : heap [65, 129] [5, 4] [0, 129] = false := by kernel_true  -- a list that contains itself
example : heap [65, 129] [5, 4] [129, 0] = false := by kernel_true  -- a pointer to a later cell
example : heap [65, 130] [5, 4] [0, 65] = false := by kernel_true  -- unknown tag

/-! ## Selections of rows -/
def table := [col15 [11,12,13,14], col15 [21,22,23,24]]
example : gatherCheck 15 4 2 [(col15 [1,1], 0, .hi 2)] table [col15 [13,14], col15 [23,24]] = true := by kernel_true
example : gatherCheck 15 4 2 [(col15 [1,1], 0, .hi 2)] table [col15 [13,14], col15 [23,25]] = false := by kernel_true
example : gatherCheck 15 4 2 [(col15 [1,1], 0, .hi 2)] table [col15 [13,14], col15 [24,23]] = false := by kernel_true
example : gatherCheck 15 4 2 [] table [col15 [13,14], col15 [23,24]] = false := by kernel_true
example : gatherCheck 15 4 2 [] table [col15 [11,12]] = false := by kernel_true
-- two lanes cannot both be the upper one of an exchange
example : gatherCheck 15 4 4 [(col15 [1,0,1,0], 0, .swap 1)] table [col15 [12,11,14,13], col15 [22,21,24,23]] = true := by kernel_true
example : gatherCheck 15 4 4 [(col15 [1,1,0,0], 0, .swap 1)] table [col15 [12,13,12,14], col15 [22,23,22,24]] = false := by kernel_true

/-- info: 'Tally.trace_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms trace_sound
/-- info: 'Tally.facts_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms facts_sound
/-- info: 'Tally.heap_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms heap_sound
