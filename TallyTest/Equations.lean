import TallyTest.Traced

/-! User-supplied code equations. -/

def sumS : Nat → Nat → Nat
  | 0, a => a
  | b+1, a => sumS b (a + (b + 1))
traced theorem sumS_match : sumS 1000 0 = 500500 := by tally
theorem sumS_if (b a : Nat) : sumS b a = if b = 0 then a else sumS (b - 1) (a + b) := by
  cases b <;> simp [sumS]
traced theorem sumS_eqn : sumS 100000 0 = 5000050000 := by tally [sumS_if]

-- a faster equation: two steps at once
theorem sumS_two (b a : Nat) : sumS b a = if b < 2 then a + b else sumS (b - 2) (a + 2 * b - 1) := by
  match b with
  | 0 => simp [sumS]
  | 1 => simp [sumS]
  | b+2 => simp [sumS]; congr 1; omega
/-- trace: [tally] checked by trace: 500 loop steps -/
#guard_msgs in set_option trace.tally true in theorem sumS_fast : sumS 1000 0 = 500500 := by tally [sumS_two]

-- an equation that is about another function changes nothing
traced theorem sumS_other : sumS 3 0 = 6 := by tally [Nat.add_comm]

-- the attribute does the same for every use
def slow (n : Nat) : Nat := if n = 0 then 0 else slow (n - 1) + 1
@[tally_eqn] theorem slow_eq (n : Nat) : slow n = n := by
  induction n with
  | zero => simp [slow]
  | succ n ih => rw [slow]; simp [ih]
theorem slow_big : slow 1000000000000 = 1000000000000 := by tally

-- a rule about a function that nobody can run
noncomputable def secret (n : Nat) : Nat := Classical.choose (⟨n + 1, rfl⟩ : ∃ m, m = n + 1)
@[tally_rule] theorem secret_eq (n : Nat) : secret n = n + 1 := Classical.choose_spec (⟨n + 1, rfl⟩ : ∃ m, m = n + 1)
noncomputable def viaSecret (n a : Nat) : Nat := if n = 0 then a else viaSecret (n - 1) (a + secret n)
traced theorem viaSecret_ok : viaSecret 10 0 = 65 := by tally

/-- info: 'sumS_eqn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms sumS_eqn
