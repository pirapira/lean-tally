import Tally.Interp
import Tally.Lib
import Tally.Vec
import Tally.Map

/-!
# The `tally` tactic, and other ways to use it

Everything here is untrusted: it only builds proof terms that the kernel checks.
-/
namespace Tally
open Lean Meta Elab Tactic

/-- how `tally` treats the closed proposition `P` -/
def prove (P : Expr) (eqns : Array Expr := #[]) : MetaM Expr := do
  let env ← getEnv
  try
    let some pf ← proveGoal P eqns | throwError (MessageData.tagged `tally.final m!"`tally` found that the goal is false:{indentExpr P}")
    return pf
  catch ex =>
    let isFinal := match ex with | .error _ msg => msg.hasTag (· == `tally.final) | _ => false
    if ex.isRuntime || isFinal || ((← ex.toMessageData.toString).splitOn "`tally.maxSteps`").length > 1 then throw ex
    -- step by step, for goals of the form `f a b = v`
    let some (_, l, r) := P.eq? | throw ex
    let callable (e : Expr) : MetaM Bool := do
      let some c := e.getAppFn.constName? | return false
      return e.isApp && !(← isConstructorApp e) && !(← isMatcher c) && (← natLit? e).isNone
    let flip := !(← callable l)
    if flip then unless ← callable r do throw ex
    setEnv env
    trace[tally] "trace checking does not apply, running step by step: {ex.toMessageData}"
    let (l, r) := if flip then (r, l) else (l, r)
    let pf ← try proveByInterp l r eqns catch _ => throw ex
    let pf ← mkLemma (← mkEq l r) pf
      m!"`tally` cannot check this goal with a trace:{indentD ex.toMessageData}\nThe kernel could not confirm it step by step either. \
        The goal may be false, or evaluation may be stuck or too deep:{indentExpr P}"
    if flip then mkEqSymm pf else return pf

/-- the value of the closed term `e`, and a proof of `e = value` -/
def compute (e : Expr) (eqns : Array Expr := #[]) : MetaM (Expr × Expr) := do
  if e.hasFVar || e.hasMVar then throwError "`tally` can only compute closed terms:{indentExpr e}"
  let v ← evalValue e eqns
  let P ← mkEq e v
  return (v, ← mkExpectedTypeHint (← prove P eqns) P)

/-- code equations to use instead of the ones that Lean generates -/
syntax tallyEqns := " [" term,+ "]"

def elabEqns : Option (TSyntax ``tallyEqns) → TermElabM (Array Expr)
  | some stx => match stx with
    | `(tallyEqns| [$hs,*]) => hs.getElems.mapM fun h => do
      let e ← instantiateMVars (← Term.elabTerm h none)
      if e.hasMVar then return (← abstractMVars e).expr else return e
    | _ => throwUnsupportedSyntax
  | none => return #[]

/-- `tally` proves closed goals by computation in the kernel, such as `f 1000000 0 = 500000500000`, `f 30 < g 40`,
or `isPrime 1000003 = true`. It adds no axioms.

Compiled code runs the functions in the goal and records tables of what they do. The kernel then checks all
entries of a table at once, with a few operations on large numbers. Where this is not possible, the kernel runs
goals of the form `f a b = v` step by step, which is much slower; `set_option trace.tally true` shows
which way was taken, and why.

`tally [h, …]` uses equations `h : ∀ x y …, f x y … = …` as the definition of `f`. -/
syntax (name := tallyStx) "tally" (tallyEqns)? : tactic

@[tactic tallyStx] def evalTally : Tactic
  | `(tactic| tally $[$h]?) => withMainContext do
    let goal ← getMainGoal
    let mut P := (← instantiateMVars (← goal.getType)).consumeMData
    if P.hasFVar then P ← zetaReduce P
    if P.hasFVar || P.hasMVar then throwError "`tally` needs a goal without variables:{indentExpr P}"
    goal.assign (← prove P (← elabEqns h))
  | _ => throwUnsupportedSyntax

/-- `tally% e` computes the closed term `e`. It is a proof of `e = v`, where `v` is the value, so
`rw [tally% (f 10)]` replaces `f 10` by its value. `tally% e using [h, …]` uses code equations as `tally [h, …]` does. -/
syntax (name := tallyTerm) "tally%" ppSpace term:max (" using" tallyEqns)? : term

private def elabClosed (t : Term) : TermElabM Expr := do
  let e ← Term.withSynthesize <| Term.elabTerm t none
  let e ← instantiateMVars e
  if e.hasSorry then throwAbortTerm
  -- a proposition is computed as a `Bool`
  if (← inferType e).isProp then mkDecide e else return e

@[term_elab tallyTerm] def elabTallyTerm : Term.TermElab := fun stx _ => match stx with
  | `(tally% $t $[using $h]?) => do
    let e ← elabClosed t
    return (← compute e (← elabEqns h)).2
  | _ => throwUnsupportedSyntax

/-- `#tally e` prints the value of the closed term `e`, after the kernel has checked it.
`#tally e using [h, …]` uses code equations as `tally [h, …]` does. -/
syntax (name := tallyCmd) "#tally" ppSpace term (" using" tallyEqns)? : command

@[command_elab tallyCmd] def elabTallyCmd : Command.CommandElab := fun stx => match stx with
  | `(command| #tally $t $[using $h]?) => withoutModifyingEnv <| Command.runTermElabM fun _ => do
    let e ← elabClosed t
    let (v, _) ← compute e (← elabEqns h)
    logInfo m!"{← mkEq e v}"
  | _ => throwUnsupportedSyntax

/-- In `conv` mode, `tally` replaces the closed term in focus by its value. -/
syntax (name := tallyConv) "tally" (tallyEqns)? : conv

@[tactic tallyConv] def evalTallyConv : Tactic
  | `(conv| tally $[$h]?) => withMainContext do
    let e ← instantiateMVars (← Conv.getLhs)
    let (v, pf) ← compute e (← elabEqns h)
    Conv.updateLhs v pf
  | _ => throwUnsupportedSyntax

/-- `tally_def x := e` computes `e` and defines `x` as its value, which later computations can use without
showing it. `x.eq : e = x` is the theorem about it. -/
syntax (name := tallyDef) "tally_def " ident (" : " term)? " := " term (" using" tallyEqns)? : command

@[command_elab tallyDef] def elabTallyDef : Command.CommandElab := fun stx => match stx with
  | `(command| tally_def $x $[: $T]? := $t $[using $h]?) => Command.runTermElabM fun _ => do
    let t ← match T with | some T => `(($t : $T)) | none => pure t
    let e ← elabClosed t
    let (v, pf) ← compute e (← elabEqns h)
    let name := (← getCurrNamespace) ++ x.getId
    let type ← inferType e
    addAndCompile <| .defnDecl { name, levelParams := [], type, value := v, hints := .abbrev, safety := .safe }
    addDecl <| .thmDecl { name := name ++ `eq, levelParams := [], type := ← mkEq e (mkConst name), value := pf }
    Term.addTermInfo' x (mkConst name) (isBinder := true)
  | _ => throwUnsupportedSyntax

end Tally
