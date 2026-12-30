import Lean
import Tally.Force
import Tally.Lang

/-!
# The `tally` tactic

Everything here is untrusted: it only builds a proof term that the kernel checks.
-/
namespace Tally
open Lean Meta Elab Tactic

deriving instance ToExpr for Exp
deriving instance ToExpr for Cond
deriving instance ToExpr for Tree

initialize registerTraceClass `tally

register_option tally.maxSteps : Nat := {
  defValue := 10000000
  descr := "maximum number of loop steps `tally` runs before giving up"
}

/-! ## Reification -/

private def natLit? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  (evalNat e).run

private def log2? (n : Nat) : Option Nat := let j := n.log2; if n = 2^j then some j else none

partial def reifyExp (xs : Array Expr) (e : Expr) : MetaM Exp := do
  let e := e.consumeMData
  if let some i := xs.idxOf? e then return .reg i
  if let some n ← natLit? e then return .const n
  let un (what : String) := throwError "{what} is not supported in{indentExpr e}"
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => return .add (← reifyExp xs a) (← reifyExp xs b)
  | Nat.add a b => return .add (← reifyExp xs a) (← reifyExp xs b)
  | Nat.succ a => return .add (← reifyExp xs a) (.const 1)
  | HSub.hSub _ _ _ _ a b => return .sub (← reifyExp xs a) (← reifyExp xs b)
  | Nat.sub a b => return .sub (← reifyExp xs a) (← reifyExp xs b)
  | HMul.hMul _ _ _ _ a b =>
    if let some c ← natLit? a then return .cmul c (← reifyExp xs b)
    if let some c ← natLit? b then return .mulc (← reifyExp xs a) c
    un "multiplication of two variables"
  | HDiv.hDiv _ _ _ _ a b =>
    let some j := (← natLit? b).bind log2? | un "division by anything but a power of 2"
    return .divPow (← reifyExp xs a) j
  | HMod.hMod _ _ _ _ a b =>
    let some j := (← natLit? b).bind log2? | un "remainder by anything but a power of 2"
    return .modPow (← reifyExp xs a) j
  | _ => un "this expression"

partial def reifyCond (xs : Array Expr) (e : Expr) : MetaM Cond := do
  let e := e.consumeMData
  let nat (ty : Expr) : MetaM Unit := do
    unless ← isDefEq ty (mkConst ``Nat) do throwError "only `Nat` comparisons are supported, not{indentExpr e}"
  match_expr e with
  | Eq ty a b => nat ty; return .eq (← reifyExp xs a) (← reifyExp xs b)
  | Ne ty a b => nat ty; return .not (.eq (← reifyExp xs a) (← reifyExp xs b))
  | LT.lt ty _ a b => nat ty; return .lt (← reifyExp xs a) (← reifyExp xs b)
  | GT.gt ty _ a b => nat ty; return .lt (← reifyExp xs b) (← reifyExp xs a)
  | LE.le ty _ a b => nat ty; return .le (← reifyExp xs a) (← reifyExp xs b)
  | GE.ge ty _ a b => nat ty; return .le (← reifyExp xs b) (← reifyExp xs a)
  | Not c => return .not (← reifyCond xs c)
  | And c d => return .and (← reifyCond xs c) (← reifyCond xs d)
  | Or c d => return .or (← reifyCond xs c) (← reifyCond xs d)
  | _ => throwError "this condition is not supported:{indentExpr e}"

partial def reifyTree (f : Expr) (xs : Array Expr) (e : Expr) : MetaM Tree := do
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then return ← reifyTree f xs (b.instantiate1 v)
  let branch (b : Expr) : MetaM Tree := do
    let .lam _ _ b _ := b | throwError "unexpected `dite` branch{indentExpr b}"
    if b.hasLooseBVars then throwError "a branch uses the proof of its condition:{indentExpr e}"
    reifyTree f xs b
  match_expr e with
  | ite _ c _ a b => return .ite (← reifyCond xs c) (← reifyTree f xs a) (← reifyTree f xs b)
  | dite _ c _ a b => return .ite (← reifyCond xs c) (← branch a) (← branch b)
  | _ =>
    if e.getAppFn == f then
      unless e.getAppNumArgs == xs.size do throwError "partial application of the function in{indentExpr e}"
      return .call (← e.getAppArgs.mapM (reifyExp xs)).toList
    if (e.find? (· == f)).isSome then throwError "not tail-recursive:{indentExpr e}"
    return .ret (← reifyExp xs e)

/-! ## Running the program -/

def Tree.step (s : State) : Tree → Except Nat (List Nat)
  | .ret e => .error (e.eval s)
  | .call es => .ok (es.map (·.eval s))
  | .ite c a b => if c.denote s then a.step s else b.step s

/-- packs a column, 64 bits per entry -/
partial def packColumn (xs : Array Nat) : Nat := go 0 xs.size where
  go (lo n : Nat) : Nat :=
    if n = 0 then 0 else if n = 1 then xs[lo]! else
      let h := n / 2; go lo h ||| (go (lo + h) (n - h) <<< (64 * h))

/-- all states of the run, by column, and the result -/
partial def runTrace (T : Tree) (s0 : List Nat) (max : Nat) : Except String (Array (Array Nat) × Nat) :=
  go s0 0 (s0.toArray.map fun _ => #[])
where
  go (s : List Nat) (k : Nat) (cols : Array (Array Nat)) : Except String (Array (Array Nat) × Nat) := do
    if s.any (· ≥ 9223372036854775808) then throw s!"a register reaches 2^63 after {k} steps"
    if k > max then throw s!"no result after {max} steps (see `tally.maxSteps`)"
    let cols := cols.mapIdx fun i c => c.push (s.getD i 0)
    let a := s.toArray
    match T.step fun i => a.getD i 0 with
    | .error v => return (cols, v)
    | .ok s' => go s' (k+1) cols

/-! ## The proof -/

private def natE : Expr := mkConst ``Nat

/-- the code equation of `f`: `∀ xs, f xs = rhs` -/
def codeEqn (f : Expr) (given? : Option Expr) : MetaM Expr := do
  if let some e := given? then return e
  let some c := f.constName? | throwError "expected a call of a defined function, got{indentExpr f}"
  let some eqn ← getUnfoldEqnFor? c (nonRec := true) | throwError "no unfolding equation for `{c}`"
  return mkConst eqn f.constLevels!

/-- A proof of `lhs = v`, where `lhs` is `f` applied to closed arguments, and the value `v`. -/
def proveByTrace (lhs : Expr) (eqn? : Option Expr) : MetaM (Expr × Nat) := do
  let f := lhs.getAppFn
  let args := lhs.getAppArgs
  let eqn ← codeEqn f eqn?
  let T ← forallTelescope (← inferType eqn) fun xs ty => do
    let some (_, l, r) := ty.eq? | throwError "not an equation:{indentExpr ty}"
    unless l == mkAppN f xs do throwError "the code equation must have the form `f x y … = …`, got{indentExpr ty}"
    unless xs.size == args.size do throwError "wrong number of arguments in{indentExpr lhs}"
    for x in xs do
      unless ← isDefEq (← inferType x) natE do throwError "only `Nat` arguments are supported"
    reifyTree f xs r
  let s0 ← args.mapM fun a => do
    let some n ← natLit? a | throwError "not a numeral:{indentExpr a}"
    return n
  let (cols, v) ← match runTrace T s0.toList (tally.maxSteps.get (← getOptions)) with
    | .ok r => pure r
    | .error m => throwError m
  let state := .forallE `i natE natE .default
  let row (s : Expr) := (Array.range args.size).map fun i => mkApp s (mkRawNatLit i)
  let F := .lam `s state (mkAppN f (row (mkBVar 0))) .default
  let hF := .lam `s state (mkAppN eqn (row (mkBVar 0))) .default
  let lits (l : List Nat) := l.foldr (fun n r => mkApp3 (mkConst ``List.cons [0]) natE (mkRawNatLit n) r)
    (mkApp (mkConst ``List.nil [0]) natE)
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let n := (cols.getD 0 #[]).size - 1
  let pf := mkAppN (mkConst ``trace_sound)
    #[F, toExpr T, hF, lits (cols.map packColumn).toList, lits s0.toList, mkRawNatLit n, mkRawNatLit v, refl]
  return (pf, v)

/-- Adds the proof as a lemma, so that only the kernel looks at it. -/
def mkKernelLemma (type proof : Expr) (onError : MessageData) : MetaM Expr := do
  let name ← mkAuxDeclName `_tally
  -- synchronously, so that a rejection is reported here
  try withOptions (Elab.async.set · false) <| addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  catch _ => throwError onError
  return mkConst name

/-! ## The interpreter, for everything else -/

/-- `if a = b` and friends on `Nat`, as a `Bool` the kernel computes directly -/
private def natTest? (c : Expr) : MetaM (Option Expr) := do
  let isNat (ty : Expr) := ty.cleanupAnnotations.isConstOf ``Nat
  let some (ty, g) := (match_expr c with
    | Eq ty a b => some (ty, mkApp2 (mkConst ``Nat.beq) a b)
    | LT.lt ty _ a b => some (ty, mkApp2 (mkConst ``Nat.ble) (mkApp (mkConst ``Nat.succ) a) b)
    | GT.gt ty _ a b => some (ty, mkApp2 (mkConst ``Nat.ble) (mkApp (mkConst ``Nat.succ) b) a)
    | LE.le ty _ a b => some (ty, mkApp2 (mkConst ``Nat.ble) a b)
    | GE.ge ty _ a b => some (ty, mkApp2 (mkConst ``Nat.ble) b a)
    | _ => none : Option (Expr × Expr)) | return none
  return if isNat ty then some g else none

/-- Rewrites a body into a form the kernel evaluates quickly:
* every call `f a b …` becomes `forceN a fun a' => … tramp (ih a' b' …)`, forcing the `Nat`s;
* `if` on `Nat` comparisons becomes `iteB`;
* arithmetic on `Nat` refers to `Nat.add` etc. directly, without instances. -/
private partial def strictBody (f ih : Expr) (arity : Nat) (e : Expr) : MetaM Expr :=
  Meta.transform e (post := fun e => do
    let nat2 (T : Expr) (op : Name) (a b : Expr) : MetaM TransformStep :=
      return if T.isConstOf ``Nat then .done (mkApp2 (mkConst op) a b) else .continue
    let test (α c x y : Expr) : MetaM TransformStep := do
      let some g ← natTest? c | return .continue
      return .done (mkApp4 (mkConst ``iteB) α g x y)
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
def proveByInterp (lhs rhs : Expr) (eqn? : Option Expr) : MetaM Expr := do
  let f := lhs.getAppFn
  let args := lhs.getAppArgs
  let eqn ← codeEqn f eqn?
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
    let thms ← #[``forceN_eq, ``tramp_eq, ``iteB_eq, ``iteB_le, ``iteB_lt].foldlM (·.addConst ·) ({} : SimpTheorems)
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
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  let β ← inferType lhs
  let hval ← if β.isConstOf ``Nat then
      pure <| mkApp3 (mkConst ``Nat.eq_of_beq_eq_true) run rhs refl
    else
      let p ← mkEq run rhs
      pure <| mkApp3 (mkConst ``of_decide_eq_true) p (← synthInstance (mkApp (mkConst ``Decidable) p)) refl
  mkEqTrans (← mkEqSymm hrun) hval

/-! ## The tactic -/

/-- `tally` proves `f a b … = v` for closed arguments, by computation in the kernel. It adds no
axioms.

* If `f` is a tail-recursive function on `Nat` whose values stay below `2^63`, compiled code records
  an execution trace and the kernel checks all steps at once with a few bignum operations.
* Otherwise the kernel runs `f` step by step, which is much slower.
  `set_option trace.tally true` shows why.

`tally [h]` uses `h : ∀ x y …, f x y … = …` as the code equation instead of `f`'s own. -/
syntax (name := tallyStx) "tally" (" [" term "]")? : tactic

/-- proves `lhs = rhs` -/
def prove (lhs rhs : Expr) (eqn? : Option Expr) : MetaM Expr := do
  let type ← mkEq lhs rhs
  let byTrace : MetaM Expr := do
    let some w ← natLit? rhs | throwError "the value is not a `Nat` numeral"
    let (pf, v) ← proveByTrace lhs eqn?
    if v = w then
      mkKernelLemma type pf "the kernel rejected the trace; a value may have reached 2^63 in a branch that was not taken"
    else return mkConst ``False  -- marks a wrong value
  let r ← try
      let pf ← byTrace
      trace[tally] "checked by trace"
      pure (some pf)
    catch ex =>
      trace[tally] "trace checking does not apply, running step by step: {ex.toMessageData}"
      pure none
  match r with
  | some pf =>
    if pf.isConstOf ``False then throwError "`tally` found that this equation is false{indentExpr type}"
    return pf
  | none =>
    mkKernelLemma type (← proveByInterp lhs rhs eqn?)
      m!"the kernel could not confirm{indentExpr type}\nThe equation may be false, or evaluation may be stuck or too deep."

@[tactic tallyStx] def evalTally : Tactic
  | `(tactic| tally $[[$h]]?) => withMainContext do
    let goal ← getMainGoal
    let ty := (← instantiateMVars (← goal.getType)).consumeMData
    let some (_, l, r) := ty.eq? | throwError "`tally` expects an equation, got{indentExpr ty}"
    if ty.hasFVar || ty.hasMVar then throwError "the goal must be closed:{indentExpr ty}"
    let eqn? ← h.mapM fun h => do instantiateMVars (← elabTerm h none)
    if (← natLit? l).isSome && (← natLit? r).isNone then
      goal.assign (← mkEqSymm (← prove r l eqn?))
    else goal.assign (← prove l r eqn?)
  | _ => throwUnsupportedSyntax

end Tally
