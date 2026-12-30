import Tally.Force
import Tally.Prove

/-!
# Step-by-step evaluation (untrusted)

The fallback for functions that `Tally.Compile` does not support: the kernel unfolds them one call at a time.
-/
namespace Tally
open Lean Meta

/-- the code equation of `f`: `∀ xs, f xs = rhs` -/
private def codeEqn (f : Expr) (eqns : Array Expr) : MetaM Expr := do
  for e in eqns do
    let about ← forallTelescope (← inferType e) fun _ ty => return (ty.eq?.map fun (_, l, _) => l.getAppFn == f).getD false
    if about then return e
  let some c := f.constName? | throwError "expected a call of a defined function, got{indentExpr f}"
  let some eqn ← getUnfoldEqnFor? c (nonRec := true) | throwError "no unfolding equation for `{c}`"
  return mkConst eqn f.constLevels!

/-- `if a = b` and friends on `Nat`, as a `Bool` the kernel computes directly -/
private def natTest? (c : Expr) : MetaM (Option (Name × Expr)) := do
  let isNat (ty : Expr) := ty.cleanupAnnotations.isConstOf ``Nat
  if let some (ty, b, t) := c.eq? then
    if ty.isConstOf ``Bool && t.isConstOf ``true then return some (``iteBool, b)
  let some (ty, g) := (match_expr c with
    | Eq ty a b => some (ty, mkApp2 (mkConst ``Nat.beq) a b)
    | LT.lt ty _ a b => some (ty, mkApp2 (mkConst ``Nat.ble) (mkApp (mkConst ``Nat.succ) a) b)
    | GT.gt ty _ a b => some (ty, mkApp2 (mkConst ``Nat.ble) (mkApp (mkConst ``Nat.succ) b) a)
    | LE.le ty _ a b => some (ty, mkApp2 (mkConst ``Nat.ble) a b)
    | GE.ge ty _ a b => some (ty, mkApp2 (mkConst ``Nat.ble) b a)
    | _ => none : Option (Expr × Expr)) | return none
  return if isNat ty then some (``iteB, g) else none

/-- Rewrites a body into a form the kernel evaluates quickly:
* every call `f a b …` becomes `forceN a fun a' => … tramp (ih a' b' …)`, forcing the `Nat`s;
* `if` on `Nat` comparisons becomes `iteB`;
* arithmetic on `Nat` refers to `Nat.add` etc. directly, without instances. -/
private partial def strictBody (f ih : Expr) (arity : Nat) (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let nat2 (T : Expr) (op : Name) (a b : Expr) : MetaM TransformStep :=
      return if T.isConstOf ``Nat then .done (mkApp2 (mkConst op) a b) else .continue
    let test (α c x y : Expr) : MetaM TransformStep := do
      let some (op, g) ← natTest? c | return .continue
      return .done (mkApp4 (mkConst op) α g x y)
    match_expr e with
    | OfNat.ofNat T n _ => return if T.isConstOf ``Nat && n.isRawNatLit then .done n else .continue
    | HAdd.hAdd T _ _ _ a b => nat2 T ``Nat.add a b
    | HSub.hSub T _ _ _ a b => nat2 T ``Nat.sub a b
    | HMul.hMul T _ _ _ a b => nat2 T ``Nat.mul a b
    | HDiv.hDiv T _ _ _ a b => nat2 T ``Nat.div a b
    | HMod.hMod T _ _ _ a b => nat2 T ``Nat.mod a b
    | ite α c _ x y => test α c x y
    | dite α c _ x y =>
      let (.lam _ _ x _, .lam _ _ y _) := (x, y) | return .continue
      if x.hasLooseBVars || y.hasLooseBVars then return .continue
      test α c x y
    | _ =>
      unless e.getAppFn == f && e.getAppNumArgs == arity do return .continue
      let β ← inferType e
      let rec go (args : List Expr) (done : Array Expr) : MetaM Expr := do
        match args with
        | [] => return mkApp2 (mkConst ``tramp) β (mkAppN ih done)
        | a :: as =>
          let ty ← whnfR (← inferType a)
          if ty.isConstOf ``Nat && !a.isFVar && !a.isRawNatLit then
            let k ← withLocalDeclD `y ty fun y => do mkLambdaFVars #[y] (← go as (done.push y))
            return mkApp3 (mkConst ``forceN) β a k
          else go as (done.push a)
      return .done (← go e.getAppArgs.toList #[]))

/-- A proof of `lhs = rhs` by running `f` with the kernel's own reduction. -/
def proveByInterp (lhs rhs : Expr) (eqns : Array Expr) : MetaM Expr := do
  let f := lhs.getAppFn
  let args := lhs.getAppArgs
  let eqn ← codeEqn f eqns
  let eqnTy ← inferType eqn
  let α ← inferType f
  unless (← getLevel α) == Level.one do throwError "unsupported type{indentExpr α}"
  let (F, h) ← forallTelescope eqnTy fun xs ty => do
    let some (_, l, body) := ty.eq? | throwError "not an equation:{indentExpr ty}"
    unless l == mkAppN f xs && xs.size == args.size do
      throwError "the code equation must have the form `f x y … = …`, got{indentExpr ty}"
    let F ← withLocalDeclD `ih α fun ih => do
      mkLambdaFVars (#[ih] ++ xs) (← strictBody f ih xs.size body)
    -- `body = F f xs`, by removing the annotations again
    let strict := (mkApp F f).beta xs
    let thms ← #[``forceN_eq, ``tramp_eq, ``iteB_eq, ``iteB_le, ``iteB_lt, ``iteBool_eq].foldlM (·.addConst ·) ({} : SimpTheorems)
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (res, _) ← simp strict ctx
    unless ← isDefEq res.expr body do throwError "could not relate the strict body to the source{indentExpr body}"
    let hb ← mkEqTrans (mkAppN eqn xs) (← mkEqSymm (← res.getProof))
    let mut h := hb
    for x in xs.reverse do h ← mkFunExt (← mkLambdaFVars #[x] h)
    return (F, h)
  let fuel := mkRawNatLit 1000000000000000000
  let h ← mkExpectedTypeHint h (← mkEq f (mkApp F f))
  let hfix := mkAppN (mkConst ``fuelFix_eq) #[α, f, F, h, fuel]
  let run := mkAppN (mkAppN (mkConst ``fuelFix) #[α, f, F, fuel]) args
  let mut hrun := hfix
  for a in args do hrun ← mkCongrFun hrun a
  let refl := reflTrue
  let β ← inferType lhs
  let hval ← if β.isConstOf ``Nat then
      pure <| mkApp3 (mkConst ``Nat.eq_of_beq_eq_true) run rhs refl
    else
      let p ← mkEq run rhs
      pure <| mkApp3 (mkConst ``of_decide_eq_true) p (← synthInstance (mkApp (mkConst ``Decidable) p)) refl
  mkEqTrans (← mkEqSymm hrun) hval

end Tally
