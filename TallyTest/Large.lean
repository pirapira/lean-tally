import Tally

/-! Long runs. -/

def sumL (b a : Nat) : Nat := if b = 0 then a else sumL (b - 1) (a + b)
def collatzL (k n acc : Nat) : Nat :=
  if n = 1 then (if k = 1 then acc else collatzL (k - 1) (k - 1) acc)
  else if n % 2 = 1 then collatzL k (3 * n + 1) (acc + 1) else collatzL k (n / 2) (acc + 1)
partial_fixpoint

set_option profiler true
theorem sum_1e6 : sumL 1000000 0 = 500000500000 := by tally
theorem collatz_3000 : collatzL 3000 3000 0 = 215063 := by tally

def triL (n : Nat) : Nat := if n = 0 then 0 else n + triL (n - 1)
theorem triL_ok : triL 200000 = 20000100000 := by tally
-- the tables of this one are checked in several parts
def fill (n : Nat) (a : Array Nat) (s : Nat) : Nat := if n = 0 then s else fill (n - 1) (a.set! (n % 1000) n) (s + a[n * 7 % 1000]!)
theorem fill_ok : fill 5000 (Array.replicate 1000 0) 0 = 12321138 := by tally
