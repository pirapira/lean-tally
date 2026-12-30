import Lean
open Lean Meta Elab Command
set_option autoImplicit false

/-- force a Nat to a literal, pass the literal on. Reducible proof: `forceN x k = k x` by rfl -/
noncomputable def forceN {α : Type} (x : Nat) (k : Nat → α) : α :=
  Nat.rec (motive := fun _ => α) (k x) (fun n _ => k n) (Nat.succ x)
-- deliberately NOT a `rfl` theorem: otherwise simp makes the kernel force a symbolic `x`
theorem forceN_eq {α : Type} (x : Nat) (k : Nat → α) : forceN x k = k x := by cases x <;> rfl
/-- trampoline: a constant head makes whnf_core return to the loop in whnf -/
def tramp {α : Type} (x : α) : α := x
/-- `f` itself is the base case, so this is `f` for *every* fuel -/
noncomputable def fuelFix {α : Type} (f : α) (F : α → α) (n : Nat) : α :=
  Nat.rec (motive := fun _ => α) f (fun _ ih => F ih) n
theorem fuelFix_eq {α : Type} {f : α} {F : α → α} (h : f = F f) (n : Nat) : fuelFix f F n = f := by
  unfold fuelFix; induction n with
  | zero => rfl
  | succ n ih => show F _ = f; rw [ih]; exact h.symm

/-- time the kernel checking `e = true` by `Eq.refl true` -/
elab "#kbench " nm:str t:term : command => liftTermElabM do
  let e ← Term.elabTermEnsuringType t (mkConst ``Bool)
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  let ty := mkApp3 (mkConst ``Eq [1]) (mkConst ``Bool) e (mkConst ``true)
  let pf := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let decl := Declaration.thmDecl { name := `kbench_tmp, levelParams := [], type := ty, value := pf }
  let env := (← getEnv).toKernelEnv
  let t0 ← IO.monoNanosNow
  let r := Kernel.Environment.addDecl env (← getOptions) decl
  match r with
  | .ok _ => let t1 ← IO.monoNanosNow; IO.println s!"{nm.getString}: ok {(t1 - t0) / 1000} us"
  | .error ex =>
    let t1 ← IO.monoNanosNow
    let k := match ex with | .declTypeMismatch .. => "rejected: does not reduce to true" | .deepRecursion => "deep recursion" | .deterministicTimeout => "timeout" | _ => "other error"
    IO.println s!"{nm.getString}: FAILED {(t1 - t0)/1000} us ({k})"

/-- evaluate a closed Nat term with compiled code (untrusted) and splice the raw literal -/
elab "big% " t:term : term => do
  let e ← Term.elabTermEnsuringType t (mkConst ``Nat)
  Term.synthesizeSyntheticMVarsNoPostponing
  let n ← unsafe evalExpr Nat (mkConst ``Nat) (← instantiateMVars e)
  return mkRawNatLit n
elab "#peakmem" : command => do
  let s ← IO.FS.readFile "/proc/self/status"
  for l in s.splitOn "\n" do if l.startsWith "VmHWM" then IO.println l

/-- pack 64-bit rows, row 0 least significant, by pairwise merging -/
partial def pack64 (xs : Array Nat) : Nat := go 0 xs.size where
  go (lo n : Nat) : Nat := if n = 0 then 0 else if n = 1 then xs[lo]! else let h := n/2; go lo h ||| (go (lo+h) (n-h) <<< (64*h))

/-- `Eq.refl true` checked by the kernel only -/
elab "krefl%" : term <= ty => do
  let ty ← instantiateMVars ty
  return mkExpectedPropHint (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)) ty
