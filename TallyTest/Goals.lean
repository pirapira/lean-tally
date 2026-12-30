import TallyTest.Traced

/-! Goals other than `f a b = v` (issue 3). -/

def sum (b a : Nat) : Nat := if b = 0 then a else sum (b - 1) (a + b)
def tri (n : Nat) : Nat := sum n 0

traced theorem lt_ok : sum 100000 0 < 5000050001 := by tally
traced theorem ne_ok : sum 100000 0 ≠ 7 := by tally
traced theorem mod_ok : sum 100000 0 % 7 = 1 := by tally
traced theorem fold_ok : (List.range 1000).foldl (· + ·) 0 = 499500 := by tally
traced theorem both_sides : sum 100 5 = sum 101 0 - 96 := by tally
traced theorem connectives : ¬ (sum 10 0 = 5 ∧ sum 10 0 = 55) ∧ (sum 3 0 = 6 ∨ sum 3 0 = 7) := by tally
traced theorem implication : (sum 10 0 = 5 → sum 9 0 = 2) ∧ (sum 10 0 = 55 ↔ sum 10 1 = 56) := by tally
traced theorem bool_goal : (tri 10 == 55 && tri 11 != 55) = true := by tally
traced theorem coerced : tri 10 == 55 := by tally
theorem true_ok : True := by tally

-- bounded quantifiers
traced theorem all_lt : ∀ n < 100, tri n * 2 = n * (n + 1) := by tally
traced theorem all_le : ∀ n ≤ 100, tri n < 5051 := by tally
traced theorem ex_lt : ∃ n < 100, tri n = 4950 := by tally
traced theorem all_fin : ∀ x : Fin 50, tri x < 1226 := by tally
traced theorem all_mem : ∀ x ∈ [1, 2, 3], ∃ y ≤ 10, y = tri x := by tally
traced theorem nested : ∀ x < 20, ∀ y < 20, tri x + tri y ≤ 380 := by tally

-- variables with values
theorem with_let : let k := 3; tri k = 6 := by tally
theorem in_context : tri 3 = 6 := by let k := 6; show tri 3 = k; tally
theorem in_proof (n : Nat) (h : n = 2) : tri 3 = 3 * n := by subst h; tally

-- goals that are false
/-- error: `tally` found that the goal is false:
  sum 100000 0 < 5000050000 -/
#guard_msgs in example : sum 100000 0 < 5000050000 := by tally
false_goal example : ¬ sum 10 0 = 55 := by tally
false_goal example : sum 10 0 = 55 ∧ sum 10 0 = 56 := by tally
false_goal example : ∀ n < 100, tri n < 4950 := by tally
false_goal example : ∃ x : Fin 50, x.val > 60 := by tally
false_goal example : (tri 10 == 54) = true := by tally
false_goal example : [tri 3] = [7] := by tally
false_goal example : False := by tally

-- goals that `tally` cannot treat
/-- error: `tally` needs a goal without variables:
  tri n = 5051 -/
#guard_msgs in example (n : Nat) : tri n = 5051 := by tally
#guard_msgs (drop error) in example : ∀ n, tri n * 2 = n * (n + 1) := by tally
def spin (n : Nat) : Nat := if n = 0 then 0 else spin (n + 1)
partial_fixpoint
/-- error: no result after 1000 steps (see `tally.maxSteps`) -/
#guard_msgs in set_option tally.maxSteps 1000 in example : spin 1 = 0 := by tally
