import Tally
set_option trace.tally true

/-! Programs outside the trace fragment, which fall back to step-by-step evaluation. -/

def grow (n a : Nat) : Nat := if n = 0 then a else grow (n - 1) (2 * a)
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem grow_62 : grow 62 1 = 4611686018427387904 := by tally
/-- trace: [tally] trace checking does not apply, running step by step: a register reaches 2^63 after 63 steps -/
#guard_msgs in theorem grow_64 : grow 64 1 = 18446744073709551616 := by tally

-- `2 * a` leaves its lane only in the branch that is not taken: refused by the checker, then interpreted
def idle (n a : Nat) : Nat := if n = 0 then a else if a < 5 then idle (n - 1) (2 * a) else idle (n - 1) (a - 1)
/--
trace: [tally] trace checking does not apply, running step by step: the kernel rejected the trace; a value may have reached 2^63 in a branch that was not taken
-/
#guard_msgs in theorem idle_ok : idle 3 9000000000000000000 = 8999999999999999997 := by tally

set_option trace.tally false
def fact (n : Nat) : Nat := if n = 0 then 1 else n * fact (n - 1)
theorem fact_25 : fact 25 = 15511210043330985984000000 := by tally
def ack (m n : Nat) : Nat := if m = 0 then n + 1 else if n = 0 then ack (m - 1) 1 else ack (m - 1) (ack m (n - 1))
termination_by (m, n)
decreasing_by all_goals simp [Prod.lex_iff]; omega
theorem ack_2_9 : ack 2 9 = 21 := by tally
def gcd' (a b : Nat) : Nat := if _h : b = 0 then a else gcd' b (a % b)
termination_by b
decreasing_by exact Nat.mod_lt _ (Nat.pos_of_ne_zero _h)
theorem gcd_ok : gcd' 1071 462 = 21 := by tally
def isEven (n : Nat) : Bool := match n with | 0 => true | 1 => false | n+2 => isEven n
theorem even_ok : isEven 1001 = false := by tally
def countdown (n : Nat) (acc : List Nat) : List Nat := if n = 0 then acc else countdown (n - 1) (n :: acc)
theorem list_ok : countdown 5 [] = [1, 2, 3, 4, 5] := by tally
-- comparisons, `dite`, and multiplication of two variables, with a list argument
def powmod (b e m acc : Nat) (log : List Nat) : Nat × List Nat :=
  if _h : e = 0 then (acc, log) else if e % 2 ≥ 1 then powmod (b * b % m) (e / 2) m (acc * b % m) (e :: log)
  else if 3 < e then powmod (b * b % m) (e / 2) m acc log else powmod (b * b % m) (e / 2) m acc (0 :: log)
termination_by e
decreasing_by all_goals omega
theorem powmod_ok : powmod 3 200 1000003 1 [] = (333986, [1, 3, 25]) := by tally

/-- info: 'fact_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms fact_25
#guard_msgs (drop error) in example : fact 5 = 121 := by tally
