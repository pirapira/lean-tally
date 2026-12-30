import TallyTest.Traced

/-! Loops that call other loops (issue 12). -/

def steps (n acc : Nat) : Nat := if n ≤ 1 then acc else steps (n / 2) (acc + 1)
termination_by n
decreasing_by omega
def total (k acc : Nat) : Nat := if k = 0 then acc else total (k - 1) (acc + steps k 0)
traced theorem total_ok : total 1000 0 = 7987 := by tally
-- three levels
def total' (j acc : Nat) : Nat := if j = 0 then acc else total' (j - 1) (acc + total j 0)
traced theorem total'_ok : total' 60 0 = 6324 := by tally
-- the inner result decides how the outer loop goes on
def search (k best arg : Nat) : Nat × Nat := if k = 0 then (best, arg) else
  if steps (k * k) 0 % 7 > best then search (k - 1) (steps (k * k) 0 % 7) k else search (k - 2) best arg
traced theorem search_ok : search 200 0 0 = (6, 127) := by tally
-- a function as an argument, that uses a variable of the loop
def sumOf (f : Nat → Nat) (n a : Nat) : Nat := if n = 0 then a else sumOf f (n - 1) (a + f n)
def outer (k a : Nat) : Nat := if k = 0 then a else outer (k - 1) (sumOf (fun x => x * k % 10) k a)
traced theorem outer_ok : outer 30 0 = 1710 := by tally
-- primes, by trial division
def noDivisor (n d : Nat) : Bool := if n < d * d then true else if n % d = 0 then false else noDivisor n (d + 1)
partial_fixpoint
def primes (n : Nat) (l : List Nat) : List Nat := if n < 2 then l else primes (n - 1) (if noDivisor n 2 then n :: l else l)
traced theorem primes_ok : primes 50 [] = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] := by tally
-- calls in a branch that is never taken
def never (n a : Nat) (l : List Nat) : List Nat := if n = 0 then a :: l else
  if a > 1000 then never (n - 1) (steps a 0) (a :: l) else never (n - 1) (a + n) l
traced theorem never_ok : never 10 0 [] = [55] := by tally
def never' (n a : Nat) : Nat := if n = 0 then a else if a > 1000 then never' (n - 1) (steps a 0) else never' (n - 1) (a + n)
traced theorem never'_ok : never' 10 0 = 55 := by tally
