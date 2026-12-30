import Tally

/-! The two benchmark programs at full size. -/

def sumL (b a : Nat) : Nat := if b = 0 then a else sumL (b - 1) (a + b)
def collatzL (k n acc : Nat) : Nat :=
  if n = 1 then (if k = 1 then acc else collatzL (k - 1) (k - 1) acc)
  else if n % 2 = 1 then collatzL k (3 * n + 1) (acc + 1) else collatzL k (n / 2) (acc + 1)
partial_fixpoint

set_option profiler true
theorem sum_1e6 : sumL 1000000 0 = 500000500000 := by tally
theorem collatz_3000 : collatzL 3000 3000 0 = 215063 := by tally
