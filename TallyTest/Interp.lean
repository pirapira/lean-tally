import TallyTest.Traced

/-! The fallback: step-by-step evaluation in the kernel, for programs that cannot be traced. -/

-- `Rat` contains proofs
def harmonic (n : Nat) (s : Rat) : Rat := if n = 0 then s else harmonic (n - 1) (s + 1 / n)
stepwise theorem harmonic_ok : harmonic 10 0 = 7381 / 2520 := by tally
-- a function as an argument that changes
def compose (n : Nat) (f : Nat → Nat) : Nat := if n = 0 then f 0 else compose (n - 1) (fun x => f (x + n))
stepwise theorem compose_ok : compose 10 id = 55 := by tally
-- a function as a result, on the right side of the goal: only the last state needs it
def adder (n k : Nat) : Nat → Nat := if n = 0 then fun x => x + k else adder (n - 1) (k + n)
traced theorem adder_ok : 60 = adder 10 0 5 := by tally

#guard_msgs (drop error) in example : harmonic 3 0 = 11 / 7 := by tally

/-- info: 'harmonic_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms harmonic_ok
