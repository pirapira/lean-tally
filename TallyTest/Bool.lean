import TallyTest.Traced

/-! Results other than `Nat`, and `Bool` conditions. -/

/-- every `k, …, 2, 1` reaches 1 under the Collatz map (starting from `n` for the first) -/
def collatzOk (k n : Nat) : Bool :=
  if n == 1 then (if k == 1 then true else collatzOk (k - 1) (k - 1))
  else if n % 2 == 1 then collatzOk k (3 * n + 1) else collatzOk k (n / 2)
partial_fixpoint
traced theorem collatzOk_3000 : collatzOk 3000 3000 = true := by tally
traced theorem collatzOk_flipped : true = collatzOk 27 27 := by tally

-- `if` with `&&`, `||`, `!`, `!=`, `<` as a `Bool`
def bools (n a : Nat) : Bool :=
  if n == 0 then a % 2 == 0 else
    if (n % 4 != 3 && !(a < 100)) || (a == 7) then bools (n - 1) (a - 50) else bools (n - 1) (a + 13)
partial_fixpoint
traced theorem bools_ok : bools 1000 0 = false := by tally

-- the recursive call under `&&` and `||`, on either side, and `bif`
def allBelow (n a : Nat) : Bool := if n = 0 then true else (a < 1000 || a % 2 == 1) && allBelow (n - 1) (a + 2)
traced theorem allBelow_true : allBelow 5000 1 = true := by tally
traced theorem allBelow_false : allBelow 5000 0 = false := by tally
def anyHit (n : Nat) : Bool := if n = 0 then false else anyHit (n - 1) || n * 5 % 1024 == 3
traced theorem anyHit_ok : anyHit 2000 = true := by tally
def viaCond (n a : Nat) : Bool := if n = 0 then decide (a < 10 ∧ a ≠ 3) else viaCond (n - 1) (a / 2 + n)
theorem viaCond_eq (n a : Nat) :
    viaCond n a = bif n == 0 then decide (a < 10 ∧ a ≠ 3) else viaCond (n - 1) (a / 2 + n) := by
  rw [viaCond]; cases n <;> simp
traced theorem viaCond_ok : viaCond 500 8 = false := by tally [viaCond_eq]

-- other result types: only the last state is needed for them
def divmod7 (n q : Nat) : Nat × Nat := if n < 7 then (q, n) else divmod7 (n - 7) (q + 1)
traced theorem divmod_ok : divmod7 100000 0 = (14285, 5) := by tally
def halves (n a b : Nat) : List Nat := if n = 0 then [a, b, a * b] else halves (n / 2) (b + 1) (a + n)
traced theorem halves_ok : halves 1000 1 2 = [1336, 671, 896456] := by tally

-- wrong answers
/-- error: `tally` found that the goal is false:
  collatzOk 27 27 = false -/
#guard_msgs in example : collatzOk 27 27 = false := by tally
false_goal example : divmod7 100000 0 = (14285, 4) := by tally

-- two recursive calls under `&&` are not a loop
def tree (n : Nat) : Bool := if n = 0 then true else tree (n - 1) && tree (n / 2)
termination_by n
decreasing_by all_goals omega
traced theorem tree_ok : tree 30 = true := by tally

/-- info: 'collatzOk_3000' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms collatzOk_3000
