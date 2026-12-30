import Lean
import Tally.Force
import Tally.Lang
import Tally.Norm

/-!
# The `tally` tactic

Everything here is untrusted: it only builds a proof term that the kernel checks.
-/
namespace Tally
open Lean Meta Elab Tactic

deriving instance ToExpr for How
deriving instance ToExpr for Exp
deriving instance ToExpr for Cond

initialize registerTraceClass `tally

register_option tally.maxSteps : Nat := {
  defValue := 10000000
  descr := "maximum number of loop steps `tally` runs before giving up"
}

register_option tally.chunk : Nat := {
  defValue := 65536
  descr := "number of loop steps that `tally` checks together if the loop multiplies or divides two \
    variables; other loops need less memory, and four times as many steps are checked together"
}

/-! ## Reification -/

private def natLit? (e : Expr) : MetaM (Option Nat) := do
  if e.hasFVar || e.hasMVar then return none
  (evalNat e).run

private def log2? (n : Nat) : Option Nat := let j := n.log2; if n = 2^j then some j else none

/-- The hints of `mul`, `div` and `mod` are filled in by `Exp.annotate`. -/
partial def reifyExp (xs : Array Expr) (e : Expr) : MetaM Exp := do
  let e := e.consumeMData
  if let some i := xs.idxOf? e then return .reg i
  if let some n ← natLit? e then return .const n
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => return .add (← reifyExp xs a) (← reifyExp xs b)
  | Nat.add a b => return .add (← reifyExp xs a) (← reifyExp xs b)
  | Nat.succ a => return .add (← reifyExp xs a) (.const 1)
  | HSub.hSub _ _ _ _ a b => return .sub (← reifyExp xs a) (← reifyExp xs b)
  | Nat.sub a b => return .sub (← reifyExp xs a) (← reifyExp xs b)
  | HMul.hMul _ _ _ _ a b =>
    if let some c ← natLit? a then return .cmul c (← reifyExp xs b)
    if let some c ← natLit? b then return .mulc (← reifyExp xs a) c
    return .mul (← reifyExp xs a) (← reifyExp xs b) false (.bits 0)
  | HDiv.hDiv _ _ _ _ a b =>
    if let some j := (← natLit? b).bind log2? then return .divPow (← reifyExp xs a) j
    return .div (← reifyExp xs a) (← reifyExp xs b) 0 false (.bits 0)
  | HMod.hMod _ _ _ _ a b =>
    if let some j := (← natLit? b).bind log2? then return .modPow (← reifyExp xs a) j
    return .mod (← reifyExp xs a) (← reifyExp xs b) 0 false (.bits 0)
  | _ => throwError "this expression is not supported:{indentExpr e}"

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

/-- Lemmas that turn `Bool` conditions into the propositions that `reifyCond` understands. -/
private def condLemmas : List Name :=
  [``beq_iff_eq, ``bne_iff_ne, ``beq_eq_false_iff_ne, ``bne_eq_false_iff_eq, ``Bool.and_eq_true, ``Bool.or_eq_true,
   ``Bool.and_eq_false_iff, ``Bool.or_eq_false_iff, ``Bool.not_eq_true', ``Bool.not_eq_false', ``Bool.not_eq_true,
   ``Bool.not_eq_false, ``decide_eq_true_eq, ``decide_eq_false_iff_not, ``Nat.beq_eq, ``Nat.ble_eq, ``Nat.blt_eq,
   ``Nat.dvd_iff_mod_eq_zero]

/-- `c'` in the fragment of `reifyCond`, and a proof of `c = c'` -/
def normCond (xs : Array Expr) (c : Expr) : MetaM (Cond × Expr × Expr) := do
  try return (← reifyCond xs c, c, ← mkEqRefl c)
  catch _ =>
    let thms ← condLemmas.foldlM (·.addConst ·) ({} : SimpTheorems)
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    let (res, _) ← simp c ctx
    return (← reifyCond xs res.expr, res.expr, ← res.getProof)

/-- a reified body -/
structure Reified where
  /-- the program; its results are expressions of type `State → α`, not functions -/
  tree : Tree Expr
  /-- the body in `if` form … -/
  body : Expr
  /-- … and a proof that the source body equals it -/
  proof : Expr

/-- Reifies the body `e` of `f`, whose arguments are `xs`. -/
partial def reifyTree (f : Expr) (xs : Array Expr) (α : Expr) (e : Expr) : MetaM Reified := do
  let e := e.consumeMData.headBeta
  if let .letE _ _ v b _ := e then return ← reifyTree f xs α (b.instantiate1 v)
  let hasCall (e : Expr) := (e.find? (· == f)).isSome
  let branch (b : Expr) : MetaM Expr := do
    let .lam _ _ b _ := b | throwError "unexpected `dite` branch{indentExpr b}"
    if b.hasLooseBVars then throwError "a branch uses the proof of its condition:{indentExpr e}"
    return b
  let ret (e : Expr) : MetaM Reified := do
    let g := .lam `s (mkConst ``State) (e.replaceFVars xs ((Array.range xs.size).map fun i => mkApp (mkBVar 0) (mkRawNatLit i))) .default
    return { tree := .ret fun _ => g, body := e, proof := ← mkEqRefl e }
  let node (c : Expr) (x y : Expr) (lem : Expr → Reified → Reified → MetaM Expr) : MetaM Reified := do
    let (c, c', hc) ← normCond xs c
    let a ← reifyTree f xs α x
    let b ← reifyTree f xs α y
    let body ← mkAppOptM ``ite #[α, c', none, a.body, b.body]
    let proof ← mkExpectedTypeHint (← lem hc a b) (← mkEq e body)
    return { tree := .ite c a.tree b.tree, body, proof }
  let isTrue (b : Expr) := mkEq b (mkConst ``true)
  if !hasCall e && !e.isAppOf ``ite && !e.isAppOf ``dite && !e.isAppOf ``cond then return ← ret e
  match_expr e with
  | ite _ c _ x y => node c x y fun hc a b => mkAppM ``ite_norm #[hc, a.proof, b.proof]
  | dite _ c _ x y => node c (← branch x) (← branch y) fun hc a b => mkAppM ``ite_norm #[hc, a.proof, b.proof]
  | cond _ b x y => node (← isTrue b) x y fun hc a b => mkAppM ``cond_norm #[hc, a.proof, b.proof]
  | and x y =>
    if hasCall x && hasCall y then throwError "not tail-recursive:{indentExpr e}"
    if hasCall y then node (← isTrue x) y (mkConst ``false) fun hc a _ => mkAppM ``and_norm #[hc, a.proof]
    else node (← isTrue y) x (mkConst ``false) fun hc a _ => mkAppM ``and_norm_left #[hc, a.proof]
  | or x y =>
    if hasCall x && hasCall y then throwError "not tail-recursive:{indentExpr e}"
    if hasCall y then node (← isTrue x) (mkConst ``true) y fun hc _ b => mkAppM ``or_norm #[hc, b.proof]
    else node (← isTrue y) (mkConst ``true) x fun hc _ b => mkAppM ``or_norm_left #[hc, b.proof]
  | _ =>
    unless e.getAppFn == f do throwError "not tail-recursive:{indentExpr e}"
    unless e.getAppNumArgs == xs.size do throwError "partial application of the function in{indentExpr e}"
    if e.getAppArgs.any hasCall then throwError "not tail-recursive:{indentExpr e}"
    let es := (← e.getAppArgs.mapM (reifyExp xs)).toList
    return { tree := .call es, body := e, proof := ← mkEqRefl e }

/-- the program as an expression of type `Tree α` -/
def Tree.expr (α : Expr) : Tree Expr → Expr
  | .ret g => mkApp2 (mkConst ``Tree.ret) α (g fun _ => 0)
  | .call es => mkApp2 (mkConst ``Tree.call) α (toExpr es)
  | .ite c a b => mkApp4 (mkConst ``Tree.ite) α (toExpr c) (a.expr α) (b.expr α)
  | .gate a => mkApp2 (mkConst ``Tree.gate) α (a.expr α)

/-! ## Running the program -/

/-- the next state, or `none` at a result -/
def Tree.step {α : Type} (s : State) : Tree α → Option (List Nat)
  | .ret _ => none
  | .call es => some (es.map (·.eval s))
  | .ite c a b => if c.denote s then a.step s else b.step s
  | .gate a => a.step s

/-- packs a column, 64 bits per entry -/
partial def packColumn (xs : Array Nat) : Nat := go 0 xs.size where
  go (lo n : Nat) : Nat :=
    if n = 0 then 0 else if n = 1 then xs[lo]! else
      let h := n / 2; go lo h ||| (go (lo + h) (n - h) <<< (64 * h))

/-- all states of the run, by column, and the last state -/
partial def runTrace {α : Type} (T : Tree α) (s0 : List Nat) (max : Nat) : Except String (Array (Array Nat) × List Nat) :=
  go s0 0 (s0.toArray.map fun _ => #[])
where
  go (s : List Nat) (k : Nat) (cols : Array (Array Nat)) : Except String (Array (Array Nat) × List Nat) := do
    if s.any (· ≥ 9223372036854775808) then throw s!"a register reaches 2^63 after {k} steps"
    if k > max then throw s!"no result after {max} steps (see `tally.maxSteps`)"
    let cols := cols.mapIdx fun i c => c.push (s.getD i 0)
    let a := s.toArray
    match T.step fun i => a.getD i 0 with
    | none => return (cols, s)
    | some s' => go s' (k+1) cols

/-! ## Hints for multiplication and division

The program is evaluated again, column by column, to find the quotients, the sizes of the factors, and
the places that need a `gate`. -/

private def allEq (xs : Array Nat) : Bool := let c := xs.getD 0 0; xs.all (· == c)

/-- how to multiply column `xs` by column `ys` -/
def mulHint (xs ys : Array Nat) : Bool × How :=
  if allEq ys then (false, .const (ys.getD 0 0)) else
  if allEq xs then (true, .const (xs.getD 0 0)) else
  let width (zs : Array Nat) := let m := zs.foldl max 0; if m = 0 then 0 else m.log2 + 1
  let (w, w') := (width xs, width ys)
  if w' ≤ w then (false, .bits w') else (true, .bits w)

/-- fills in the hints and returns the column of values, or fails if a value reaches `2^63` -/
def Exp.annotate (cols : Array (Array Nat)) (n : Nat) : Exp → Except String (Exp × Array Nat)
  | .reg i => .ok (.reg i, cols.getD i #[])
  | .const c => do return (.const c, ← small (Array.replicate n c))
  | .add a b => do
    let (a, x) ← a.annotate cols n; let (b, y) ← b.annotate cols n
    return (.add a b, ← small (x.zipWith (· + ·) y))
  | .sub a b => do
    let (a, x) ← a.annotate cols n; let (b, y) ← b.annotate cols n
    return (.sub a b, x.zipWith (· - ·) y)
  | .mulc a c => do let (a, x) ← a.annotate cols n; return (.mulc a c, ← small (x.map (· * c)))
  | .cmul c a => do let (a, x) ← a.annotate cols n; return (.cmul c a, ← small (x.map (c * ·)))
  | .divPow a j => do let (a, x) ← a.annotate cols n; let c := 2^j; return (.divPow a j, x.map (· / c))
  | .modPow a j => do let (a, x) ← a.annotate cols n; let c := 2^j; return (.modPow a j, x.map (· % c))
  | .mul a b _ _ => do
    let (a, x) ← a.annotate cols n; let (b, y) ← b.annotate cols n
    let (swap, how) := mulHint x y
    return (.mul a b swap how, ← small (x.zipWith (· * ·) y))
  | .div a b _ _ _ => do
    let (a, x) ← a.annotate cols n; let (b, y) ← b.annotate cols n
    let q := x.zipWith (· / ·) y
    let (swap, how) := mulHint q y
    return (.div a b (packColumn q) swap how, q)
  | .mod a b _ _ _ => do
    let (a, x) ← a.annotate cols n; let (b, y) ← b.annotate cols n
    let q := x.zipWith (· / ·) y
    let (swap, how) := mulHint q y
    return (.mod a b (packColumn q) swap how, x.zipWith (· % ·) y)
where
  small (xs : Array Nat) : Except String (Array Nat) :=
    if xs.any (· ≥ 9223372036854775808) then throw "an intermediate value reaches 2^63" else return xs

def Exp.needsHints : Exp → Bool
  | .reg _ | .const _ => false
  | .add a b | .sub a b => a.needsHints || b.needsHints
  | .mulc a _ | .cmul _ a | .divPow a _ | .modPow a _ => a.needsHints
  | .mul .. | .div .. | .mod .. => true

def Cond.needsHints : Cond → Bool
  | .eq a b | .lt a b | .le a b => a.needsHints || b.needsHints
  | .not c => c.needsHints
  | .and c d | .or c d => c.needsHints || d.needsHints

def Tree.needsHints {α : Type} : Tree α → Bool
  | .ret _ => false
  | .call es => es.any (·.needsHints)
  | .ite c a b => c.needsHints || a.needsHints || b.needsHints
  | .gate a => a.needsHints

def Cond.annotate (cols : Array (Array Nat)) (n : Nat) : Cond → Except String (Cond × Array Bool)
  | .eq a b => cmp .eq (· == ·) a b
  | .lt a b => cmp .lt (· < ·) a b
  | .le a b => cmp .le (· ≤ ·) a b
  | .not c => do let (c, x) ← c.annotate cols n; return (.not c, x.map (!·))
  | .and c d => do
    let (c, x) ← c.annotate cols n; let (d, y) ← d.annotate cols n
    return (.and c d, x.zipWith (· && ·) y)
  | .or c d => do
    let (c, x) ← c.annotate cols n; let (d, y) ← d.annotate cols n
    return (.or c d, x.zipWith (· || ·) y)
where
  cmp (mk : Exp → Exp → Cond) (op : Nat → Nat → Bool) (a b : Exp) : Except String (Cond × Array Bool) := do
    let (a, x) ← a.annotate cols n; let (b, y) ← b.annotate cols n
    return (mk a b, x.zipWith op y)

/-- `m` marks the steps that reach this subtree -/
def Tree.annotate {α : Type} (cols : Array (Array Nat)) (m : Array Bool) : Tree α → Except String (Tree α)
  | .ret g => .ok (.ret g)
  | .gate a => a.annotate cols m
  | .call es =>
    let go cols := es.mapM fun e => (·.1) <$> e.annotate cols m.size
    match go cols with
    | .ok es => .ok (.call es)
    | .error _ => return .gate (.call (← go (gated cols)))
  | .ite c a b => do
    let go cols := do
      let (c, x) ← c.annotate cols m.size
      return (c, m.zipWith (· && ·) x, m.zipWith (· && !·) x)
    match go cols with
    | .ok (c, ma, mb) => return .ite c (← a.annotate cols ma) (← b.annotate cols mb)
    | .error _ =>
      let cols := gated cols
      let (c, ma, mb) ← go cols
      return .gate (.ite c (← a.annotate cols ma) (← b.annotate cols mb))
where
  gated (cols : Array (Array Nat)) := cols.map fun c => c.zipWith (fun x b => if b then x else 0) m

/-! ## The proof -/

private def natE : Expr := mkConst ``Nat

/-- the code equation of `f`: `∀ xs, f xs = rhs` -/
def codeEqn (f : Expr) (given? : Option Expr) : MetaM Expr := do
  if let some e := given? then return e
  let some c := f.constName? | throwError "expected a call of a defined function, got{indentExpr f}"
  let some eqn ← getUnfoldEqnFor? c (nonRec := true) | throwError "no unfolding equation for `{c}`"
  return mkConst eqn f.constLevels!

/-- Adds the proof as a lemma, so that only the kernel looks at it. -/
def mkKernelLemma (type proof : Expr) (onError : MessageData) : MetaM Expr := do
  let name ← mkAuxDeclName `_tally
  -- synchronously, so that a rejection is reported here
  try withOptions (Elab.async.set · false) <| addDecl (.thmDecl { name, levelParams := [], type, value := proof })
  catch _ => throwError onError
  return mkConst name

/-- Proof of `lhs = v` by an execution trace, where `lhs` is `f` applied to numerals. -/
inductive TraceResult where
  | proof (e : Expr)
  /-- the result differs from `v` -/
  | differs

def proveByTrace (lhs v : Expr) (eqn? : Option Expr) : MetaM TraceResult := do
  let f := lhs.getAppFn
  let args := lhs.getAppArgs
  let α ← inferType lhs
  unless (← getLevel α) == Level.one do throwError "unsupported result type{indentExpr α}"
  let decEq ← synthInstance (← mkAppM ``DecidableEq #[α])
  let s0 ← args.mapM fun a => do
    let some n ← natLit? a | throwError "not a `Nat` numeral:{indentExpr a}"
    return n
  let eqn ← codeEqn f eqn?
  let (T, eqn) ← forallTelescope (← inferType eqn) fun xs ty => do
    let some (_, l, r) := ty.eq? | throwError "not an equation:{indentExpr ty}"
    unless l == mkAppN f xs do throwError "the code equation must have the form `f x y … = …`, got{indentExpr ty}"
    unless xs.size == args.size do throwError "wrong number of arguments in{indentExpr lhs}"
    for x in xs do
      unless ← isDefEq (← inferType x) natE do throwError "only `Nat` arguments are supported"
    let R ← reifyTree f xs α r
    return (R.tree, ← mkLambdaFVars xs (← mkEqTrans (mkAppN eqn xs) R.proof))
  let (cols, last) ← ofExcept <| runTrace T s0.toList (tally.maxSteps.get (← getOptions))
  let state := mkConst ``State
  let row (s : Expr) := (Array.range args.size).map fun i => mkApp s (mkRawNatLit i)
  let lits (l : List Nat) := l.foldr (fun n r => mkApp3 (mkConst ``List.cons [0]) natE (mkRawNatLit n) r)
    (mkApp (mkConst ``List.nil [0]) natE)
  let F := .lam `s state (mkAppN f (row (mkBVar 0))) .default
  let hF := .lam `s state (mkAppN eqn (row (mkBVar 0))).headBeta .default
  let refl := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``true)
  -- compare the result with `v` first, to tell a false equation from an unsupported trace
  let lastE := .lam `i natE (mkApp4 (mkConst ``List.getD [0]) natE (lits last) (mkBVar 0) (mkRawNatLit 0)) .default
  let out := mkAppN (mkConst ``Tree.outB) #[α, decEq, lastE, v, T.expr α]
  let out ← ofExceptKernelException (Kernel.whnf (← getEnv) {} out)
  if out.isConstOf ``false then return .differs
  unless out.isConstOf ``true do throwError "the kernel cannot evaluate the result{indentExpr out}"
  let mut pf := mkAppN (mkConst ``result_sound) #[α, decEq, F, T.expr α, hF, lits last, v, refl]
  -- one lemma for every `chunk` steps, from the last to the first
  let steps := (cols.getD 0 #[]).size - 1
  let chunk := max 1 (tally.chunk.get (← getOptions)) * if T.needsHints then 1 else 4
  let call (s : List Nat) := mkAppN f (s.toArray.map mkRawNatLit)
  let state (i : Nat) := (cols.map (·.getD i 0)).toList
  for j in (List.range ((steps + chunk - 1) / chunk)).reverse do
    let lo := j * chunk
    let n := min chunk (steps - lo)
    let (s, s') := (state lo, state (lo + n))
    let Rs := lits (cols.map fun c => packColumn (c.extract lo (lo + n + 1))).toList
    let check (T : Tree Expr) : MetaM Expr :=
      mkKernelLemma (mkApp3 (mkConst ``Eq [1]) α (call s) (call s'))
        (mkAppN (mkConst ``trace_sound) #[α, F, T.expr α, hF, Rs, lits s, lits s', mkRawNatLit n, refl])
        "the kernel rejected the trace"
    let annotated (_ : Unit) : MetaM (Tree Expr) :=   -- a function, so that it only runs when needed
      ofExcept <| T.annotate (cols.map (·.extract lo (lo + n))) (Array.replicate n true)
    -- without multiplications, only an overflow in a branch that is not taken needs the annotations
    let part ← if T.needsHints then check (← annotated ()) else
      try check T catch _ => check (← annotated ())
    pf := mkAppN (mkConst ``Eq.trans [1]) #[α, call s, call s', v, part, pf]
  return .proof pf

/-! ## The interpreter, for everything else -/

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

* If `f` is tail-recursive with `Nat` arguments that stay below `2^63`, compiled code records
  an execution trace and the kernel checks all steps at once with a few bignum operations.
* Otherwise the kernel runs `f` step by step, which is much slower.
  `set_option trace.tally true` shows why.

`tally [h]` uses `h : ∀ x y …, f x y … = …` as the code equation instead of `f`'s own. -/
syntax (name := tallyStx) "tally" (" [" term "]")? : tactic

/-- proves `lhs = rhs` -/
def prove (lhs rhs : Expr) (eqn? : Option Expr) : MetaM Expr := do
  let type ← mkEq lhs rhs
  let byTrace : MetaM (Option Expr) := do
    match ← proveByTrace lhs rhs eqn? with
    | .differs => return none
    | .proof pf => return some (← mkKernelLemma type pf "the kernel rejected the trace")
  let r ← try
      let pf ← byTrace
      if pf.isSome then trace[tally] "checked by trace"
      pure (some pf)
    catch ex =>
      trace[tally] "trace checking does not apply, running step by step: {ex.toMessageData}"
      pure none
  match r with
  | some (some pf) => return pf
  | some none => throwError "`tally` found that this equation is false{indentExpr type}"
  | none =>
    mkKernelLemma type (← proveByInterp lhs rhs eqn?)
      m!"the kernel could not confirm{indentExpr type}\nThe equation may be false, or evaluation may be stuck or too deep."

/-- a numeral or a constructor application -/
private def isValue (e : Expr) : MetaM Bool := do
  if (← natLit? e).isSome then return true
  let some c := e.consumeMData.getAppFn.constName? | return false
  return (← getEnv).isConstructor c

@[tactic tallyStx] def evalTally : Tactic
  | `(tactic| tally $[[$h]]?) => withMainContext do
    let goal ← getMainGoal
    let ty := (← instantiateMVars (← goal.getType)).consumeMData
    let some (_, l, r) := ty.eq? | throwError "`tally` expects an equation, got{indentExpr ty}"
    if ty.hasFVar || ty.hasMVar then throwError "the goal must be closed:{indentExpr ty}"
    let eqn? ← h.mapM fun h => do instantiateMVars (← elabTerm h none)
    if (← isValue l) && !(← isValue r) then
      goal.assign (← mkEqSymm (← prove r l eqn?))
    else goal.assign (← prove l r eqn?)
  | _ => throwUnsupportedSyntax

end Tally
