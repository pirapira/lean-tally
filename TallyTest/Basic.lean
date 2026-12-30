import Tally

/-! Programs that `tally` must evaluate, with expected values computed separately in Python. -/

def sum (b a : Nat) : Nat := if b = 0 then a else sum (b - 1) (a + b)
theorem sum_1e4 : sum 10000 0 = 50005000 := by tally
theorem sum_flipped : 5050 = sum 100 0 := by tally
theorem sum_zero_steps : sum 0 7 = 7 := by tally

/-- info: 'sum_1e4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sum_1e4

/-- Total stopping time of `k, k-1, …, 1`. Termination is open, which does not matter here. -/
def collatz (k n acc : Nat) : Nat :=
  if n = 1 then (if k = 1 then acc else collatz (k - 1) (k - 1) acc)
  else if n % 2 = 1 then collatz k (3 * n + 1) (acc + 1) else collatz k (n / 2) (acc + 1)
partial_fixpoint
theorem collatz_300 : collatz 300 300 0 = 14167 := by tally

-- every connective and comparison, `dite`, `let`, truncated subtraction
def mix (n a b : Nat) : Nat :=
  if _h : n = 0 then a + b else
    let m := n - 1
    if n % 4 = 0 ∧ a < b then mix m (b - a) (a + 1)
    else if n % 4 ≠ 1 ∨ ¬ b ≤ 50 then mix m (a * 2 % 1024) (b / 8 + n)
    else if n > 90 ∧ a ≥ b then mix m (a - 1000) (2 * b) else mix m (a + 3) (b + a)
termination_by n
decreasing_by all_goals omega
theorem mix_200 : mix 200 5 9 = 38 := by tally
theorem mix_5000 : mix 5000 5 9 = 38 := by tally

-- `tally` is an everyday word: importing the tactic must not reserve it
def tallyVotes (tally : Nat) : Nat := let tally := tally + 1; tally
example (tally : Nat) (h : tally = 2) : tally + 1 = 3 := by simp [h]
theorem tally : tallyVotes 1 = 2 := by tally
