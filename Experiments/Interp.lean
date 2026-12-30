import Experiments.Base
open Lean
set_option autoImplicit false
set_option maxRecDepth 100000
abbrev FUEL : Nat := 1000000000000
def sum (b a : Nat) : Nat := if b = 0 then a else sum (b-1) (a+b)

noncomputable def sumK (b a : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) sum
    (fun _ ih b a => Nat.rec (motive := fun _ => Nat) a
      (fun b' _ => Nat.rec (motive := fun _ => Nat) 0 (fun a' _ => tramp (ih b' a')) (Nat.succ (Nat.add a b))) b) FUEL b a
theorem sumK_eq : sumK = sum := by
  have key : ∀ n : Nat, (Nat.rec (motive := fun _ => Nat → Nat → Nat) sum
    (fun _ ih b a => Nat.rec (motive := fun _ => Nat) a
      (fun b' _ => Nat.rec (motive := fun _ => Nat) 0 (fun a' _ => tramp (ih b' a')) (Nat.succ (Nat.add a b))) b) n) = sum := by
    intro n; induction n with
    | zero => rfl
    | succ n ih => funext b a; dsimp only; rw [ih]; cases b with
      | zero => rw [sum]; rfl
      | succ b => rw [sum]; rfl
  funext b a; exact congrFun (congrFun (key FUEL) b) a
#print axioms sumK_eq
#kbench "tuned 1e4" (Nat.beq (sumK 10000 0) 50005000)
#kbench "tuned 1e5" (Nat.beq (sumK 100000 0) 5000050000)
#peakmem
