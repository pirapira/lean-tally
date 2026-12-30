import Tally
set_option trace.tally true

/-! Multiplication and division of variables. Each `#guard_msgs` checks that the trace was used. -/

/-- no number from `d` up to the square root of `n` divides `n` -/
def noDivisor (n d : Nat) : Bool :=
  if n < d * d then true else if d ∣ n then false else noDivisor n (d + 1)
termination_by n + 1 - d
decreasing_by have := Nat.le_mul_self d; omega
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem prime_1e9 : noDivisor 1000000007 2 = true := by tally
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem not_prime : noDivisor (31607 * 31607) 2 = false := by tally

/-- the checker proves a statement about all `k` -/
theorem noDivisor_spec (n d : Nat) (h : noDivisor n d = true) : ∀ k, d ≤ k → k * k ≤ n → ¬ k ∣ n := by
  fun_induction noDivisor n d with
  | case1 d hd => intro k hk hn; have := Nat.mul_le_mul hk hk; omega
  | case2 => contradiction
  | case3 d hd hdvd ih =>
    intro k hk hn
    by_cases e : k = d
    · exact e ▸ hdvd
    · exact ih h k (by omega) hn
theorem prime_1e9' : ∀ k, 2 ≤ k → k * k ≤ 1000000007 → ¬ k ∣ 1000000007 := noDivisor_spec _ _ prime_1e9

-- both factors vary, and the modulus is a register
def powmod (b e m acc : Nat) : Nat :=
  if e = 0 then acc else if e % 2 = 1 then powmod (b * b % m) (e / 2) m (acc * b % m) else powmod (b * b % m) (e / 2) m acc
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem powmod_ok : powmod 3 1000000006 1000000007 1 = 1 := by tally
def gcd' (a b : Nat) : Nat := if b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (by omega)
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem gcd_ok : gcd' 4807526976 2971215073 = 1 := by tally

-- division by constants other than powers of 2, and by a register
def lcg (n x s : Nat) : Nat :=
  if n = 0 then s else lcg (n - 1) ((x * 48271 + 11) % 2147483647) ((s + x / (n + 1) + x / 10) % 1000003)
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem lcg_ok : lcg 5000 1 0 = 442492 := by tally
def digitSum (n s : Nat) : Nat := if n = 0 then s else digitSum (n / 10) (s + n % 10)
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem digitSum_ok : digitSum 9223372036854775807 0 = 88 := by tally

-- `x / 0 = 0` and `x % 0 = x`
def byZero (n a : Nat) : Nat := if n = 0 then a else byZero (n - 1) (a + 100 / (n % 4) + 100 % (n % 4))
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem byZero_ok : byZero 100 0 = 7100 := by tally

-- products near 2^63, and a product that would overflow in the branch not taken
def edge (n a b : Nat) : Bool := if n = 0 then a * b == 9223372036854775807 else a * b / b == a && edge (n - 1) b a
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem edge_ok : edge 6 153092023 60247241209 = true := by tally
def idle (n a : Nat) : Nat := if n = 0 then a else if a < 5 then idle (n - 1) (2 * a) else idle (n - 1) (a - 1)
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem idle_ok : idle 3 9000000000000000000 = 8999999999999999997 := by tally
def untaken (n a : Nat) : Nat := if n = 0 then a else if 3000000000 < a then untaken (n - 1) (a / 3) else untaken (n - 1) (a * a + n)
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem untaken_ok : untaken 200 2 = 1733868276312 := by tally

-- several chunks, including sizes 1 and one that does not divide the number of steps
def fibMod (n a b m : Nat) : Nat := if n = 0 then a else fibMod (n - 1) b ((a + b) % m) m
/-- trace: [tally] checked by trace -/
#guard_msgs in set_option tally.chunk 1 in theorem fib_1 : fibMod 50 0 1 1000 = 25 := by tally
/-- trace: [tally] checked by trace -/
#guard_msgs in set_option tally.chunk 7 in theorem fib_7 : fibMod 50 0 1 1000 = 25 := by tally
/-- trace: [tally] checked by trace -/
#guard_msgs in set_option tally.chunk 0 in theorem fib_0 : fibMod 0 5 1 1000 = 5 := by tally
/-- error: `tally` found that this equation is false
  noDivisor 91 2 = true -/
#guard_msgs in example : noDivisor 91 2 = true := by tally

/-- info: 'prime_1e9'' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms prime_1e9'

/-! Hints are untrusted: wrong ones are rejected. One step from `(x, y)` to `(x op y, y)`. -/
open Tally
def col1 (xs : List Nat) : Nat := xs.foldr (fun x r => x + 18446744073709551616 * r) 0
def step1 (e : Exp) (x y z : Nat) : Bool :=
  traceCheck (α := Nat) (.call [e, .reg 1]) [col1 [x, z], col1 [y, y]] [x, y] [z, y] 1
macro "kernel_true" : tactic => `(tactic| exact (by decide +kernel))
example : step1 (.div (.reg 0) (.reg 1) 14 false (.bits 3)) 100 7 14 = true := by kernel_true  -- right quotient
example : step1 (.div (.reg 0) (.reg 1) 14 true (.bits 4)) 100 7 14 = true := by kernel_true  -- the same with the factors exchanged
example : step1 (.div (.reg 0) (.reg 1) 14 false (.const 7)) 100 7 14 = true := by kernel_true  -- the same with a constant divisor
example : step1 (.div (.reg 0) (.reg 1) 13 false (.bits 3)) 100 7 13 = false := by kernel_true  -- quotient too small
example : step1 (.div (.reg 0) (.reg 1) 15 false (.bits 3)) 100 7 15 = false := by kernel_true  -- quotient too large
example : step1 (.div (.reg 0) (.reg 1) 14 false (.bits 2)) 100 7 14 = false := by kernel_true  -- divisor wider than claimed
example : step1 (.div (.reg 0) (.reg 1) 14 false (.const 6)) 100 7 14 = false := by kernel_true  -- wrong constant
example : step1 (.div (.reg 0) (.reg 1) 0 false (.bits 0)) 100 0 0 = true := by kernel_true  -- division by zero
example : step1 (.div (.reg 0) (.reg 1) 5 false (.bits 0)) 100 0 5 = false := by kernel_true  -- wrong quotient for division by zero
example : step1 (.div (.reg 0) (.reg 1) (14 + 18446744073709551616) false (.bits 3)) 100 7 14 = false := by kernel_true  -- quotient column too long
example : step1 (.mod (.reg 0) (.reg 1) 14 false (.bits 3)) 100 7 2 = true := by kernel_true  -- right remainder
example : step1 (.mod (.reg 0) (.reg 1) 13 false (.bits 3)) 100 7 9 = false := by kernel_true  -- remainder not below the divisor
example : step1 (.mul (.reg 0) (.reg 1) false (.bits 32)) 3037000499 3037000499 9223372030926249001 = true := by kernel_true  -- just below 2^63
example : step1 (.mul (.reg 0) (.reg 1) false (.bits 32)) 4294967296 2147483648 9223372036854775808 = false := by kernel_true  -- 2^63
example : step1 (.mul (.reg 0) (.reg 1) false (.bits 33)) 4294967296 4294967296 0 = false := by kernel_true  -- 2^64 wraps to 0
example : step1 (.mul (.reg 0) (.reg 1) false (.bits 63)) 9223372036854775807 9223372036854775807 1 = false := by kernel_true  -- far too large
example : step1 (.mul (.reg 0) (.reg 1) false (.const 9223372036854775807)) 2 9223372036854775807 18446744073709551614 = false := by kernel_true  -- too large, by a constant
