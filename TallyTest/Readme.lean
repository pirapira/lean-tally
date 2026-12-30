import TallyTest.Traced

/-! The examples in `README.md`, in the same order -/

def sum (b a : Nat) : Nat := if b = 0 then a else sum (b - 1) (a + b)

theorem sum_1e6 : sum 1000000 0 = 500000500000 := by tally

/-- no number from `d` up to the square root of `n` divides `n` -/
def noDivisor (n d : Nat) : Bool :=
  if n < d * d then true else if d ∣ n then false else noDivisor n (d + 1)
termination_by n + 1 - d
decreasing_by have := Nat.le_mul_self d; omega

theorem noDivisor_1e12 : noDivisor 1000000000039 2 = true := by tally

def sieve (n : Nat) : Array Bool := Id.run do
  let mut a := Array.replicate n true
  for i in [2:n] do
    if a[i]! then
      for k in [i : n / i + 1] do
        a := a.set! (i * k) false
  return a

theorem primes_below_500 : ((List.range 500).filter fun i => i ≥ 2 && (sieve 500)[i]!).length = 95 := by tally

/-- info: sum 100 0 = 5050 -/
#guard_msgs in #tally sum 100 0

example (x : Nat) (h : x < 5000) : x < sum 100 0 := by rw [tally% (sum 100 0)]; omega
