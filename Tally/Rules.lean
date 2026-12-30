import Lean
import Tally.Prim

/-!
# Rewrite rules

`@[tally_rule]` marks equations between data in registers that the front end uses for library functions,
such as `UInt8.ofNat x + UInt8.ofNat y = UInt8.ofNat ((x + y) % 2^8)`. The arguments of the left side are
values as `Tally.Types` represents them. The right side is compiled further.
-/
namespace Tally
open Lean Meta

structure Rules where
  tree : DiscrTree Name := {}
  /-- the functions that rules are about -/
  heads : NameSet := {}
  deriving Inhabited

initialize ruleExt : SimpleScopedEnvExtension (Name × Name × Array DiscrTree.Key) Rules ←
  registerSimpleScopedEnvExtension {
    addEntry := fun d (n, h, ks) => { tree := d.tree.insertKeyValue ks n, heads := d.heads.insert h }
    initial := {}
  }

def hasRules (f : Name) : CoreM Bool := return (ruleExt.getState (← getEnv)).heads.contains f

initialize registerBuiltinAttribute {
  name := `tally_rule
  descr := "rewrite rule for the front end of `tally`"
  add := fun decl _ kind => do
    let (_, _) ← MetaM.run (s := {}) <| do
      let info ← getConstInfo decl
      let (_, _, ty) ← forallMetaTelescopeReducing info.type
      let some (_, l, _) := ty.eq? | throwError "`tally_rule` expects an equation"
      let some h := l.getAppFn.constName? | throwError "`tally_rule` expects a function application on the left"
      let ks ← DiscrTree.mkPath l
      ruleExt.add (decl, h, ks) kind
    return ()
}

/-- code equations, by function -/
initialize eqnExt : SimpleScopedEnvExtension (Name × Name) (NameMap Name) ←
  registerSimpleScopedEnvExtension { addEntry := fun d (f, e) => d.insert f e, initial := {} }

initialize registerBuiltinAttribute {
  name := `tally_eqn
  descr := "a code equation `f x y … = …` that `tally` uses for `f` instead of its definition; \
    on a definition that is not recursive: do not unfold it, but keep its results in a table"
  add := fun decl _ kind => do
    if (← getConstInfo decl).isDefinition then
      eqnExt.add (decl, decl) kind
      return
    let (_, _) ← MetaM.run (s := {}) <| do
      let (_, _, ty) ← forallMetaTelescopeReducing (← getConstInfo decl).type
      let some f := ty.eq?.bind fun (_, l, _) => l.getAppFn.constName? | throwError "`tally_eqn` expects an equation `f x y … = …`"
      eqnExt.add (f, decl) kind
    return ()
}

/-- the functions that `@[tally_view]` marks, by the type that they produce -/
initialize viewExt : SimpleScopedEnvExtension (Name × Name) (NameMap Name) ←
  registerSimpleScopedEnvExtension { addEntry := fun d (T, f) => d.insert T f, initial := {} }

initialize registerBuiltinAttribute {
  name := `tally_view
  descr := "a function `f : R → T`, so that `tally` can hold values of type `T` as values of type `R`"
  add := fun decl _ kind => do
    let (_, _) ← MetaM.run (s := {}) <| forallTelescopeReducing (← getConstInfo decl).type fun xs T => do
      if xs.isEmpty then throwError "`tally_view` expects a function"
      let some T := T.getAppFn.constName? | throwError "`tally_view` expects a function to an inductive type"
      viewExt.add (T, decl) kind
    return ()
}

/-- `f : R → T` and `R`, for a type `T` with a view `f` -/
def view? (T : Expr) : MetaM (Option (Expr × Expr)) := do
  let some c := T.getAppFn.constName? | return none
  let some f := (viewExt.getState (← getEnv)).find? c | return none
  let f ← mkConstWithFreshMVarLevels f
  let ty ← inferType f
  let n ← forallTelescopeReducing ty fun xs _ => return xs.size
  let (ms, bis, ty) ← forallMetaTelescopeReducing ty (some (n-1))
  let .forallE _ R b _ ← whnf ty | return none
  unless !b.hasLooseBVars && (← isDefEq b T) do return none
  for m in ms, bi in bis do
    if bi.isInstImplicit && !(← m.mvarId!.isAssigned) then m.mvarId!.assign (← synthInstance (← inferType m))
  return some (← instantiateMVars (mkAppN f ms), ← instantiateMVars R)

/-- Rewrites `e` with a rule: the new expression, and a proof. `default T` is some value of type `T`. -/
def applyRule? (e : Expr) (default : Expr → MetaM Expr) : MetaM (Option (Expr × Expr)) := do
  -- `e` can have more arguments than the rule, such as the state after a loop in `StateM`
  for (n, extra) in ← (ruleExt.getState (← getEnv)).tree.getMatchWithExtra e do
    let more := e.getAppArgs.extract (e.getAppNumArgs - extra)
    let e := e.getAppPrefix (e.getAppNumArgs - extra)
    let c ← mkConstWithFreshMVarLevels n
    let (ms, bis, ty) ← forallMetaTelescopeReducing (← inferType c)
    let some (_, l, r) := ty.eq? | continue
    unless ← withReducibleAndInstances (isDefEq l e) do continue
    let ok ← (ms.zip bis).allM fun (m, bi) => do
      if ← m.mvarId!.isAssigned then return true
      let T ← instantiateMVars (← inferType m)
      if bi.isInstImplicit then
        match (← trySynthInstance T).toOption, T with
        | some i, _ => m.mvarId!.assign i; return true
        | none, .app (.const ``Inhabited [u]) T => m.mvarId!.assign (mkApp2 (mkConst ``Inhabited.mk [u]) T (← default T)); return true
        | none, _ => return false
      -- side conditions that hold by definition
      let some (_, a, b) := T.eq? | return false
      unless ← isDefEq a b do return false
      m.mvarId!.assign (← mkEqRefl a)
      return true
    if ok then
      let pf ← more.foldlM (fun pf a => mkCongrFun pf a) (← instantiateMVars (mkAppN c ms))
      return some ((← instantiateMVars r).beta more, pf)
  return none

end Tally
