import Experiments.TraceSound
open Lean
def cols (N b0 : Nat) : Nat × Nat := Id.run do
  let mut A := Array.mkEmpty N; let mut B := Array.mkEmpty N
  let mut a := 0; let mut b := b0
  for _ in [0:N] do A := A.push a; B := B.push b; a := a + b; b := b - 1
  return (pack64 A, pack64 B)
theorem t : sum 1000000 0 = 500000500000 :=
  sum_of_chk (n := 1000000) (big% (cols 1000001 1000000).1) (big% (cols 1000001 1000000).2) krefl%
#print axioms t
