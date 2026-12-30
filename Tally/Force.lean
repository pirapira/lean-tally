/-!
# Forcing evaluation in the kernel

The kernel evaluates lazily. `forceN x k` makes it compute `x` to a literal and pass that literal on.
-/
namespace Tally

/-- `k x`, but the kernel reduces `x` to a literal first: the major premise `Nat.succ x` of
`Nat.rec` is computed with GMP, and the recursor rule hands its predecessor to `k`. -/
noncomputable def forceN {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k x) (fun n _ => k n) (Nat.succ x)

/-- Deliberately not proved by plain `rfl`. If it were, `simp` would leave the kernel to check the
step by unfolding, and the kernel would then force `x` even when `x` is symbolic. -/
theorem forceN_eq {α : Type} (x : Nat) (k : Nat → α) : forceN x k = k x := by cases x <;> rfl

/-- The identity. A constant at the head of a loop body makes the kernel's `whnf_core` return to the
iterative loop in `whnf`; without it, every iteration uses C++ stack. -/
def tramp {α : Type} (x : α) : α := x
theorem tramp_eq {α : Type} (x : α) : tramp x = x := by unfold tramp; exact Eq.refl x

/-- `f`, computed by unfolding its body `F` at most `fuel` times along any chain of calls.
The base case is `f` itself, so this equals `f` for every `fuel`. -/
noncomputable def fuelFix {α : Type} (f : α) (F : α → α) (fuel : Nat) : α :=
  Nat.rec (motive := fun _ => α) f (fun _ ih => F ih) fuel

theorem fuelFix_eq {α : Type} {f : α} {F : α → α} (h : f = F f) (fuel : Nat) : fuelFix f F fuel = f := by
  unfold fuelFix
  induction fuel with
  | zero => rfl
  | succ n ih => show F _ = f; rw [ih]; exact h.symm

/-- `if` on a `Bool`. The kernel reduces this in two steps, while `if a = b` makes it unfold a
`Decidable` instance every time. -/
noncomputable def iteB {α : Type} (b : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x b

theorem iteB_eq {α : Type} (a b : Nat) (x y : α) : iteB (Nat.beq a b) x y = if a = b then x else y := by
  cases h : Nat.beq a b
  · rw [ite_eq_right (Nat.ne_of_beq_eq_false h)]; rfl
  · rw [ite_eq_left (Nat.eq_of_beq_eq_true h)]; rfl
theorem iteB_le {α : Type} (a b : Nat) (x y : α) : iteB (Nat.ble a b) x y = if a ≤ b then x else y := by
  cases h : Nat.ble a b
  · rw [ite_eq_right (fun h' => by rw [Nat.ble_eq.mpr h'] at h; exact absurd h (by decide))]; rfl
  · rw [ite_eq_left (Nat.ble_eq.mp h)]; rfl
/-- `Nat.blt`, unfolded -/
theorem iteB_lt {α : Type} (a b : Nat) (x y : α) :
    iteB (Nat.ble (Nat.succ a) b) x y = if a < b then x else y := iteB_le (a+1) b x y

/-- `iteB` for conditions `b = true`. A separate constant, so that `iteBool_eq` cannot apply to the
comparisons that `iteB_eq` and the others are about. -/
noncomputable def iteBool {α : Type} (b : Bool) (x y : α) : α := Bool.rec (motive := fun _ => α) y x b
theorem iteBool_eq {α : Type} (b : Bool) (x y : α) : iteBool b x y = if b = true then x else y := by
  cases b <;> rfl

end Tally
