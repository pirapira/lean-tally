import Tally
set_option trace.tally true

/-! User-supplied code equations, pattern matching, and calls to other recursive functions. -/

def sumS : Nat → Nat → Nat
  | 0, a => a
  | b+1, a => sumS b (a + (b + 1))

-- pattern matching is outside the trace fragment, so this falls back …
set_option trace.tally false in
theorem sumS_match : sumS 1000 0 = 500500 := by tally

-- … unless an equation with `if` is supplied
theorem sumS_if (b a : Nat) : sumS b a = if b = 0 then a else sumS (b - 1) (a + b) := by
  cases b <;> simp [sumS]
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem sumS_eqn : sumS 100000 0 = 5000050000 := by tally [sumS_if]

-- an equation that is not about the function in the goal is refused
#guard_msgs (drop error, drop trace) in example : sumS 3 0 = 6 := by tally [Nat.add_comm]

-- a loop that calls another recursive function
set_option trace.tally false
def steps (n acc : Nat) : Nat := if n ≤ 1 then acc else steps (n / 2) (acc + 1)
termination_by n
decreasing_by omega
def total (k acc : Nat) : Nat := if k = 0 then acc else total (k - 1) (acc + steps k 0)
theorem total_ok : total 200 0 = 1153 := by tally
/-- info: 'sumS_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumS_eqn
