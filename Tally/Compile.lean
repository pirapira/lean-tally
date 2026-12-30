import Tally.Types
import Tally.Rules

/-!
# The compiler (untrusted)

It turns Lean terms into `Code`, together with proofs about them, which the kernel checks. The compiler is
written in continuation-passing style: `compile e k` produces code that computes `e` and passes the value to
`k`, with a proof that `e` equals the value. Values are expressions over registers, which are free variables.
-/
namespace Tally
open Lean Meta

/-- A function that gets a table, or a trace if it is a loop that only the goal calls. -/
structure Fun where
  /-- `fun caps args proofs => f …` for some defined function `f`, unless `inline` holds -/
  fn : Expr
  /-- the number of registers that `f`'s static arguments refer to -/
  caps : Nat
  args : Array Expr
  proofs : Nat
  /-- `none` for a decision -/
  res : Option Expr
  nargs : Nat
  nres : Nat
  loop : Bool
  /-- if this is a literal of a recursive type: its registers -/
  data : Option (Array GReg) := none
  /-- the body of `fn` is an expression from the program, and not the call of a function -/
  inline : Bool := false
  deriving Inhabited

/-- the position of the heap table, and of the first loop, while the number of functions is unknown -/
def heapTable : Nat := 1000000

structure CompileState where
  funs : Array Fun := #[]
  sites : Std.HashMap Nat Site := {}
  hints : Array Hint := #[]
  steps : Nat := 0
  /-- terms that are not literals -/
  notGround : IO.Ref (Std.HashSet Expr)

structure CompileCtx where
  X : Types
  /-- newest first -/
  env : List Expr := []
  /-- values only, no control flow -/
  pure : Bool := false
  /-- for the goal itself -/
  main : Bool := false
  /-- code equations that the user gave -/
  eqns : Array Expr := #[]
  /-- definitions with case distinctions become functions with a table of their own -/
  outline : Bool := false
  /-- the proposition that is decided by the function which is being compiled, if it is an `inline` one -/
  self : Option Expr := none
  hN : Expr
  /-- `fun rec tag row => …`, see `Types.mkCell`, and its default value -/
  cell : Expr
  d0 : Expr
  width : Nat

abbrev CompileM := ReaderT CompileCtx <| StateRefT CompileState MetaM

structure Out where
  code : Code OutInfo
  /-- a proof of `Code.vc … code env`. Its binders are in the form of `Out.bind`. -/
  pf : Expr
  /-- the type of `pf` -/
  type : Expr

instance : Inhabited Out := ⟨⟨.leaf [], default, default⟩⟩

/-- the last instruction, and its proof -/
def endWith (code : Code OutInfo) (pf : Expr) : MetaM Out := return ⟨code, pf, ← inferType pf⟩

/-! A proof has a binder for every instruction. If each of them went through the rest of the proof to replace its
variable, this would take quadratic time. So `Out.bind` only notes the variable, and `settle` replaces all
of them together. -/

/-- `later x b` directly below a binder says that `x` is its variable -/
def later (x b : Expr) : Expr := mkApp2 (mkConst `Tally.later) x b

/-- `fun xs => …`, for the instruction `code` before `o` -/
def Out.bind (o : Out) (xs : Array Expr) (code : Code OutInfo) : MetaM Out := do
  let mut (pf, type) := (o.pf, o.type)
  for x in xs.reverse do
    let d ← x.fvarId!.getDecl
    pf := .lam d.userName d.type (later x pf) .default
    type := .forallE d.userName d.type (later x type) .default
  return { code, pf, type }

/-- replaces the variables of `Out.bind`, which are bound at the given depths -/
partial def settle (e : Expr) : Expr := (go e 0 |>.run ({}, {})).1
where
  go (e : Expr) (d : Nat) : StateM (Std.HashMap FVarId Nat × Std.HashMap (Expr × Nat) Expr) Expr := do
    if !e.hasFVar then return e
    if let .fvar x := e then return match (← get).1[x]? with | some i => .bvar (d - 1 - i) | none => e
    if let some r := (← get).2[(e, d)]? then return r
    let r ← match e with
      | .app (.app (.const `Tally.later _) (.fvar x)) b =>
        modify fun (m, c) => (m.insert x (d - 1), c)
        go b d
      | .app f a => pure <| .app (← go f d) (← go a d)
      | .lam n t b i => pure <| .lam n (← go t d) (← go b (d+1)) i
      | .forallE n t b i => pure <| .forallE n (← go t d) (← go b (d+1)) i
      | .letE n t v b i => pure <| .letE n (← go t d) (← go v d) (← go b (d+1)) i
      | .mdata m b => pure <| .mdata m (← go b d)
      | .proj S i b => pure <| .proj S i (← go b d)
      | _ => pure e
    modify fun (m, c) => (m, c.insert (e, d) r)
    return r

/-- what to do with a value -/
structure Kont where
  run : Expr → Pf → CompileM Out
  /-- in tail position of a loop: the loop, and what to do with the arguments of a call to it -/
  loop : Option (Expr × (Array Expr → Pf → CompileM Out)) := none
  /-- in tail position of a loop: how to return a term as it is -/
  raw : Option (Name × (Expr → Pf → CompileM Out)) := none
  /-- in tail position -/
  final : Bool := false

/-- the continuation for `e'`, where `p : e = e'` -/
def Kont.map (k : Kont) (p : Pf) : Kont where
  run v q := do k.run v (← p.trans q)
  loop := k.loop.map fun (f, l) => (f, fun rs q => do l rs (← p.trans q))
  raw := k.raw.map fun (c, r) => (c, fun e q => do r e (← p.trans q))
  final := k.final

def impure {α : Type} : CompileM α := throw (.internal impureId)
def needCode : CompileM Unit := do if (← read).pure then impure

def tick : CompileM Unit := do
  let s ← get
  if s.steps > (if (← read).outline then 50000 else 8000) then
    if (← read).outline then throwError "the program is too large" else throw (.internal outlineId)
  set { s with steps := s.steps + 1 }

def newHint (h : Hint := .gate false) : CompileM Nat := modifyGet fun s => (s.hints.size, { s with hints := s.hints.push h })

def natVal? (e : Expr) : MetaM (Option Nat) := do
  if let some n ← natLit? e then return some n
  if e.hasFVar || e.hasMVar then return none
  if e.isAppOf ``leN || e.isAppOf ``eqN || e.isAppOf ``selN || e.isAppOf ``HAnd.hAnd || e.isAppOf ``HOr.hOr || e.isAppOf ``HXor.hXor
      || e.isAppOf ``HDiv.hDiv || e.isAppOf ``HMod.hMod || e.isAppOf ``HAdd.hAdd || e.isAppOf ``HMul.hMul || e.isAppOf ``HSub.hSub then
    match Kernel.whnf (← getEnv) {} e with
    | .ok (.lit (.natVal n)) => return some n
    | _ => return none
  return none

/-- a value of type `Nat` as an expression on the registers -/
partial def reify (e : Expr) : CompileM Exp := do
  let env := (← read).env
  if let some i := env.idxOf? e then return .reg i
  if let some n ← natVal? e then return .const n
  match_expr e with
  | HAdd.hAdd _ _ _ _ a b => return .add (← reify a) (← reify b)
  | HSub.hSub _ _ _ _ a b => return .sub (← reify a) (← reify b)
  | HMul.hMul _ _ _ _ a b => do
    if let some c ← natVal? b then return .mul (← reify a) (.const c) (← newHint (.mul false (.const c)))
    if let some c ← natVal? a then return .mul (.const c) (← reify b) (← newHint (.mul true (.const c)))
    return .mul (← reify a) (← reify b) (← newHint)
  | HDiv.hDiv _ _ _ _ a b => do
    if let some c ← natVal? b then
      if c = 2^c.log2 then return .divPow (← reify a) c.log2
    return .div (← reify a) (← reify b) (← newHint)
  | HMod.hMod _ _ _ _ a b => do
    if let some c ← natVal? b then
      if c = 2^c.log2 then return .modPow (← reify a) c.log2
    return .mod (← reify a) (← reify b) (← newHint)
  | HAnd.hAnd _ _ _ _ a b => return .land (← reify a) (← reify b)
  | HOr.hOr _ _ _ _ a b => return .lor (← reify a) (← reify b)
  | HXor.hXor _ _ _ _ a b => return .xor (← reify a) (← reify b)
  | leN a b => return .le (← reify a) (← reify b)
  | eqN a b => return .eq (← reify a) (← reify b)
  | selN c a b => return .sel (← reify c) (← reify a) (← reify b)
  | _ => throwError "this expression is not supported:{indentExpr e}"

/-! ## Code with proofs -/

def natOp (op cls inst : Name) (a b : Expr) : Expr :=
  mkApp6 (mkConst op [0, 0, 0]) natE natE natE (mkApp2 (mkConst cls [0]) natE (mkConst inst)) a b
def addE (a b : Expr) : Expr := natOp ``HAdd.hAdd ``instHAdd ``instAddNat a b
def subE (a b : Expr) : Expr := natOp ``HSub.hSub ``instHSub ``instSubNat a b
def modE (a b : Expr) : Expr := natOp ``HMod.hMod ``instHMod ``Nat.instMod a b
def xorE (a b : Expr) : Expr := natOp ``HXor.hXor ``instHXorOfXorOp ``Nat.instXorOp a b
def andE (a b : Expr) : Expr := natOp ``HAnd.hAnd ``instHAndOfAndOp ``Nat.instAndOp a b
def orE (a b : Expr) : Expr := natOp ``HOr.hOr ``instHOrOfOrOp ``Nat.instOrOp a b
def leE (a b : Expr) : Expr := mkApp2 (mkConst ``leN) a b
def eqE (a b : Expr) : Expr := mkApp2 (mkConst ``eqN) a b
def selE (c a b : Expr) : Expr := mkApp3 (mkConst ``selN) c a b
def bitE (r : Expr) : Expr := mkApp (mkConst ``bit) r
def eqNat (a b : Expr) : Expr := mkApp3 (mkConst ``Eq [1]) natE a b
def isOdd (r : Expr) : Expr := eqNat (modE r (lit 2)) (lit 1)
def notE (p : Expr) : Expr := mkApp (mkConst ``Not) p

/-- puts `val` in a register `x`; `k x h` gets a proof of `x = val` -/
def letReg (val : Expr) (k : Expr → Expr → CompileM Out) : CompileM Out := do
  needCode
  let e ← reify val
  withLocalDeclD `x natE fun x => withLocalDeclD `h (eqNat x val) fun h => do
    let o ← withReader (fun c => { c with env := x :: c.env }) (k x h)
    o.bind #[x, h] (.letE e o.code)

/-- requires `x = y` -/
def same (x y : Expr) (k : Expr → CompileM Out) : CompileM Out := do
  needCode
  let (a, b) := (← reify x, ← reify y)
  withLocalDeclD `h (eqNat x y) fun h => do
    let o ← k h
    o.bind #[h] (.same a b o.code)

/-- requires that `r` is odd -/
def assertOdd (r : Expr) (k : Expr → CompileM Out) : CompileM Out := do
  needCode
  let c ← reify r
  withLocalDeclD `h (isOdd r) fun h => do
    let o ← k h
    o.bind #[h] (.assert c o.code)

/-- looks up a row of table `t` with `len` columns; `fact` is what is known about it -/
def site (t len : Nat) (s : Site) (fact : List Expr → MetaM Expr) (k : List Expr → Expr → CompileM Out) : CompileM Out := do
  needCode
  let i ← newHint
  modify fun st => { st with sites := st.sites.insert i s }
  let decls := (Array.range len).map fun j => ((`y).appendIndexAfter j, fun _ => pure natE)
  withLocalDeclsD decls fun ys => do
    withLocalDeclD `hy (← fact ys.toList) fun h => do
      let o ← withReader (fun c => { c with env := ys.toList ++ c.env }) (k ys.toList h)
      o.bind (ys.push h) (.site t len i o.code)

/-- runs `f` for a value, without control flow -/
def pureRun (f : Kont → CompileM Out) : CompileM (Expr × Pf) := do
  let r ← IO.mkRef none
  discard <| withReader (fun c => { c with pure := true }) <| f { run := fun v p => do r.set (some (v, p)); return default }
  let some r ← r.get | throwError "internal: no value"
  return r

/-- `x`, or `none` if it needs control flow -/
def tryPure {α : Type} (x : CompileM α) : CompileM (Option α) := do
  let s ← get
  try return some (← x)
  catch e => match e with
    | .internal id _ => if id == impureId then set { s with steps := (← get).steps }; return none else throw e
    | _ => throw e

def oddProof (n : Nat) : Expr :=
  let r := lit n
  if n % 2 = 1 then mkApp2 (mkConst ``odd_of) r (mkApp2 (mkConst ``Eq.refl [1]) boolE (mkConst ``true))
  else mkApp2 (mkConst ``not_odd_of) r (mkApp2 (mkConst ``Eq.refl [1]) boolE (mkConst ``false))

/-- control flow: `pos` if `r` is odd, else `neg` -/
def branch (r : Expr) (pos neg : Expr → CompileM Out) : CompileM Out := do
  if let some n ← natVal? r then
    return ← if n % 2 = 1 then pos (oddProof n) else neg (oddProof n)
  needCode
  let c ← reify r
  let i ← newHint
  let j ← newHint
  let a ← withLocalDeclD `h (isOdd r) fun h => do let o ← pos h; o.bind #[h] (.gate i o.code)
  let b ← withLocalDeclD `h (notE (isOdd r)) fun h => do let o ← neg h; o.bind #[h] (.gate j o.code)
  return ⟨.ite c a.code b.code, mkApp4 (mkConst ``And.intro) a.type b.type a.pf b.pf, mkAnd a.type b.type⟩

/-! ## Values -/

/-- the type of the data in `e`, unless it is a function, a type, a proof or an instance -/
def isData (T : Expr) : MetaM Bool := do
  let T' ← whnfD T
  if T'.isSort || T'.isForall then return false
  if ← isProp T then return false
  return (← isClass? T).isNone

/-- the number of times the variable of `b` occurs, where occurrences below binders count twice -/
partial def occurs (b : Expr) (i : Nat := 0) (under : Bool := false) : Nat :=
  if b.looseBVarRange ≤ i then 0 else
  match b with
  | .bvar j => if i = j then (if under then 2 else 1) else 0
  | .app f a => occurs f i under + occurs a i under
  | .lam _ t b _ | .forallE _ t b _ => occurs t i under + occurs b (i+1) true
  | .letE _ t v b _ => occurs t i under + occurs v i under + occurs b (i+1) under
  | .mdata _ b | .proj _ _ b => occurs b i under
  | _ => 0

/-- From `f a₁ … aₙ` to the application where argument `i` is `v`, with `p : aᵢ = v`. Later arguments that are
proofs about it are transported. -/
partial def congrAt (f : Expr) (args : Array Expr) (i : Nat) (v : Expr) (p : Pf) : MetaM (Array Expr × Pf) := do
  let a := args[i]!
  let T ← inferType a
  if p.isNone && (a == v || f.hasFVar || args.any (·.hasFVar)) then return (args.set! i v, none)
  -- the arguments whose types depend on argument `i`
  let (dep, depRes) ← withLocalDeclD `z T fun z => do
    let mut dep := #[]
    let mut fty ← inferType f
    for j in [0:args.size] do
      unless fty.isForall do fty ← whnf fty
      let .forallE _ d b _ := fty | throwError "internal: argument {j} of{indentExpr f}\nin{indentExpr (mkAppN f args)}\nhas type{indentExpr fty}"
      -- default values may mention other arguments
      if j > i && d.cleanupAnnotations.containsFVar z.fvarId! then dep := dep.push j
      fty := b.instantiate1 (if j = i then z else args[j]!)
    return (dep, fty.containsFVar z.fvarId!)
  let p ← match p with
    | some p => pure p
    | none =>
      if depRes || !dep.isEmpty then return (args.set! i v, none)
      -- The kernel compares closed terms by evaluating them. So there, it must not have to find out that they are equal.
      mkExpectedTypeHint (← mkEqRefl v) (← mkEq a v)
  if dep.isEmpty then
    return (args.set! i v, some (← congrFun1 T (fun z => return mkAppN f (args.set! i z)) p))
  for j in dep do
    unless ← isProp (← inferType args[j]!) do throwError "the type of an argument depends on another argument:{indentExpr args[j]!}"
  let l := mkAppN f args
  let motive ← withLocalDeclD `z T fun z => do withLocalDeclD `hz (← mkEq a z) fun hz => do
    mkLambdaFVars #[z, hz] (← mkEq l (mkAppN f (← transport T a dep z hz args.size)))
  let q ← mkAppOptM ``Eq.rec #[T, a, motive, ← mkEqRefl l, v, p]
  return (← transport T a dep v p args.size, some q)
where
  /-- the arguments before `n`, with `z` in place of argument `i`, where `hz : a = z` -/
  transport (T a : Expr) (dep : Array Nat) (z hz : Expr) (n : Nat) : MetaM (Array Expr) := do
    let mut new := args.set! i z
    for j in [0:n] do
      if dep.contains j then
        -- the type of argument `j`, as a function of `z` and `hz`
        let motive ← withLocalDeclD `w T fun w => do withLocalDeclD `hw (← mkEq a w) fun hw => do
          let .forallE _ Q _ _ ← whnf (← inferType (mkAppN f ((← transport T a dep w hw j).extract 0 j))) | throwError "internal: transport"
          mkLambdaFVars #[w, hw] Q
        new := new.set! j (← mkAppOptM ``Eq.rec #[T, a, motive, args[j]!, z, hz])
    return new

/-- the registers of a value, if it is not a new cell -/
partial def regsOf (T v : Expr) : CompileM (Array Expr) := do
  let X := (← read).X
  let isCtor ← isConstructorApp v
  match ← X.enc T with
  | .nat => return #[v]
  | .bool =>
    if v.isConstOf ``true then return #[lit 1]
    if v.isConstOf ``false then return #[lit 0]
    return #[v.appArg!]
  | .scalar .. => return #[v.appArg!]
  | .int => return #[v.appFn!.appArg!, v.appArg!]
  | .struct _ fields => fieldRegs fields (v.getAppArgs.extract (v.getAppNumArgs - fields.size) v.getAppNumArgs)
  | .sum ctors kinds =>
    if v.isAppOf ``dec then
      let mut l := v.appArg!
      let mut rs := #[]
      while l.isAppOfArity ``List.cons 3 do rs := rs.push l.appFn!.appArg!; l := l.appArg!
      return rs
    unless isCtor do throwError "internal: not a value{indentExpr v}"
    let some i := ctors.findIdx? fun (c, _, _) => c.getAppFn == v.getAppFn | throwError "internal: unknown constructor"
    let (_, fields, pos) := ctors[i]!
    let rs ← fieldRegs fields (v.getAppArgs.extract (v.getAppNumArgs - fields.size) v.getAppNumArgs)
    let mut out := #[lit i] ++ kinds.map fun _ => lit 0
    for p in pos, r in rs do out := out.set! (p+1) r
    return out
  | .view f R =>
    unless v.isApp && v.appFn! == f do throwError "internal: not a value{indentExpr v}"
    regsOf R v.appArg!
  | .ptr _ =>
    if v.isAppOf ``ptr then return #[v.appArg!]
    impure
where
  fieldRegs (fields vs : Array Expr) : CompileM (Array Expr) := do
    let mut rs := #[]
    for f in fields, v in vs do rs := rs ++ (← regsOf f v)
    return rs

/-- `fun l => decode T [l[0], l[1], …]` -/
def decodeList (T : Expr) (n : Nat) : CompileM Expr := do
  let X := (← read).X
  withLocalDeclD `l (mkApp (mkConst ``List [0]) natE) fun l => do
    let rs := (Array.range n).map fun i => mkApp4 (mkConst ``List.getD [0]) natE l (lit i) (lit 0)
    mkLambdaFVars #[l] (← X.decode T rs)

/-- what is known about a row of the heap table -/
def cellFact (ys : List Expr) : CompileM Expr := do
  let c ← read
  mkEq (mkApp c.X.hd ys.head!) (c.cell.beta #[c.X.hd, modE ys.head! (lit (2^tagBits)), natList ys])

def lengths (xs : Array Nat) : Nat := xs.foldl (· + ·) 0

mutual

/-- Puts value `v` in registers, which may need new cells. -/
partial def materialize (T v : Expr) (k : Array Expr → Pf → CompileM Out) : CompileM Out := do
  let X := (← read).X
  match ← X.enc T with
  | .struct c fields =>
    let vs := v.getAppArgs.extract (v.getAppNumArgs - fields.size) v.getAppNumArgs
    fieldsM c fields vs fun rs p => k rs p
  | .sum ctors kinds =>
    if v.isAppOf ``dec then return ← k (← regsOf T v) none
    let some i := ctors.findIdx? fun (c, _, _) => c.getAppFn == v.getAppFn | throwError "internal: not a value{indentExpr v}"
    let (c, fields, pos) := ctors[i]!
    let vs := v.getAppArgs.extract (v.getAppNumArgs - fields.size) v.getAppNumArgs
    fieldsM c fields vs fun rs p => do
      let mut out := #[lit i] ++ kinds.map fun _ => lit 0
      for p in pos, r in rs do out := out.set! (p+1) r
      k out p
  | .ptr i =>
    X.check
    if v.isAppOf ``ptr then return ← k #[v.appArg!] none
    let some c := (← X.boxed.get)[i]!.ctors.find? fun c => c.fn.getAppFn == v.getAppFn | throwError "internal: not a value{indentExpr v}"
    let vs := v.getAppArgs.extract (v.getAppNumArgs - c.fields.size) v.getAppNumArgs
    if c.fields.isEmpty then
      k #[lit c.tag] (some (← mkEqSymm (← nullary i c.tag)))
    else
      needCode
      fieldsM c.fn c.fields vs fun rs p => do
        let width := (← read).width
        let args ← rs.toList.mapM reify
        site heapTable width (.alloc c.tag args) (cellFactM (← read)) fun ys hy => do
          let y0 := ys.head!
          -- the fields of the cell are `rs`
          sameAll (ys.toArray.extract 1 (rs.size+1)) rs fun hs => do
            assertOdd (eqE (modE y0 (lit (2^tagBits))) (lit c.tag)) fun ht => do
              -- `ptr y0 = C ys`
              let q ← loaded i c y0 ys hy ht
              -- `C ys = C rs`
              let q ← rewriteRegs (fun zs => return mkAppN c.fn (← X.decodeFields X.ptrVal c.fields zs)) (ys.toArray.extract 1 (rs.size+1)) rs hs q
              k #[y0] (← p.trans (some (← mkEqSymm q)))
  | .view f R =>
    unless v.isApp && v.appFn! == f do throwError "internal: not a value{indentExpr v}"
    materialize R v.appArg! fun rs p => do k rs (← p.congr R (mkApp f ·))
  | _ => k (← regsOf T v) none

partial def cellFactM (c : CompileCtx) (ys : List Expr) : MetaM Expr :=
  mkEq (mkApp c.X.hd ys.head!) (c.cell.beta #[c.X.hd, modE ys.head! (lit (2^tagBits)), natList ys])

/-- `ptr y0 = C (fields ys)`, where `hy` is the fact about the cell and `ht : y0 % 64 = tag` as a condition -/
partial def loaded (i : Nat) (c : Ctor) (y0 : Expr) (ys : List Expr) (hy ht : Expr) : CompileM Expr := do
  let ctx ← read
  let X := ctx.X
  let t := modE y0 (lit (2^tagBits))
  let ht := mkApp4 (mkConst ``Iff.mpr) (eqNat t (lit c.tag)) (isOdd (eqE t (lit c.tag))) (mkApp2 (mkConst ``eq_iff) t (lit c.tag)) ht
  let f ← withLocalDeclD `t natE fun t => mkLambdaFVars #[t] (ctx.cell.beta #[X.hd, t, natList ys])
  let h ← mkEqTrans hy (← mkCongrArg f ht)
  let h ← mkCongrArg X.proj[i]! h
  let v := mkAppN c.fn (← X.decodeFields X.ptrVal c.fields (ys.toArray.extract 1 ys.length))
  mkExpectedTypeHint h (← mkEq (← X.ptrVal i y0) v)

/-- `ptr tag = C`, for a constructor without fields -/
partial def nullary (i tag : Nat) : CompileM Expr := do
  let ctx ← read
  let X := ctx.X
  let some c := (← X.boxed.get)[i]!.ctors.find? (·.tag == tag) | throwError "internal: unknown tag"
  let h := mkApp2 ctx.hN (lit tag) (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (lit (tag+1)) (lit (2^tagBits)) (mkApp2 (mkConst ``Eq.refl [1]) boolE (mkConst ``true)))
  let h ← mkCongrArg X.proj[i]! h
  mkExpectedTypeHint h (← mkEq (← X.ptrVal i (lit tag)) c.fn)

partial def sameAll (xs ys : Array Expr) (k : Array Expr → CompileM Out) (i : Nat := 0) (hs : Array Expr := #[]) : CompileM Out := do
  if i < xs.size then same xs[i]! ys[i]! fun h => sameAll xs ys k (i+1) (hs.push h) else k hs

/-- from `q : a = f xs` to `a = f ys`, with `hs : xs = ys` -/
partial def rewriteRegs (f : Array Expr → MetaM Expr) (xs ys hs : Array Expr) (q : Expr) : CompileM Expr := do
  let mut q := q
  let mut cur := xs
  for i in [0:xs.size] do
    let g ← withLocalDeclD `z natE fun z => do mkLambdaFVars #[z] (← f (cur.set! i z))
    q ← mkEqTrans q (← mkCongrArg g hs[i]!)
    cur := cur.set! i ys[i]!
  return q

/-- materializes the arguments of a constructor -/
partial def fieldsM (c : Expr) (fields vs : Array Expr) (k : Array Expr → Pf → CompileM Out) (i : Nat := 0) (done : Array Expr := #[])
    (rs : Array Expr := #[]) (p : Pf := none) : CompileM Out := do
  if i < fields.size then
    materialize fields[i]! vs[i]! fun r q => do
      let v ← (← read).X.decode fields[i]! r
      let q ← q.congr fields[i]! fun z => mkAppN c (done ++ #[z] ++ vs.extract (i+1) vs.size)
      fieldsM c fields vs k (i+1) (done.push v) (rs ++ r) (← p.trans q)
  else k rs p

end

/-- names the registers of a value, so that using it several times costs nothing -/
partial def bind (T v : Expr) (k : Expr → Pf → CompileM Out) : CompileM Out := do
  if (← read).pure then return ← k v none
  if v.isAppOf ``ptr then return ← k v none
  match ← (← read).X.enc T with
  | .nat =>
    if v.isFVar || isNumLit v then k v none else
    if let some n ← natVal? v then return ← k (lit n) none
    letReg v fun x h => do k x (some (← mkEqSymm h))
  | .bool =>
    if v.isConst then k v none else reg1 v.appFn! v.appArg!
  | .scalar .. => reg1 v.appFn! v.appArg!
  | .int =>
    let g := v.appFn!.appFn!
    let (a, b) := (v.appFn!.appArg!, v.appArg!)
    bind natE a fun a' p => bind natE b fun b' q => do
      k (mkApp2 g a' b') (← (← p.congr natE (mkApp2 g · b)).trans (← q.congr natE (mkApp2 g a' ·)))
  | .sum .. =>
    if v.isAppOf ``dec then
      let rs ← regsOf T v
      regs v.appFn! rs 0 none
    else ctor v
  | .view f R => bind R v.appArg! fun r p => do k (mkApp f r) (← p.congr R (mkApp f ·))
  | .struct .. | .ptr _ => ctor v
where
  reg1 (f r : Expr) : CompileM Out := bind natE r fun r p => do k (mkApp f r) (← p.congr natE (mkApp f ·))
  regs (d : Expr) (rs : Array Expr) (i : Nat) (p : Pf) : CompileM Out := do
    if i < rs.size then
      bind natE rs[i]! fun r q => do
        regs d (rs.set! i r) (i+1) (← p.trans (← q.congr natE fun z => mkApp d (natList (rs.set! i z).toList)))
    else k (mkApp d (natList rs.toList)) p
  ctor (v : Expr) : CompileM Out := do
    let f := v.getAppFn
    let args := v.getAppArgs
    let .const c _ := f | throwError "internal: not a value{indentExpr v}"
    let some (.ctorInfo info) := (← getEnv).find? c | throwError "internal: not a value{indentExpr v}"
    fields f args info.numParams none
  fields (f : Expr) (args : Array Expr) (i : Nat) (p : Pf) : CompileM Out := do
    if i < args.size then
      let T ← inferType args[i]!
      bind T args[i]! fun v q => do
        fields f (args.set! i v) (i+1) (← p.trans (← q.congr T fun z => mkAppN f (args.set! i z)))
    else k (mkAppN f args) p

/-- Names the values `rs`, and changes `p : e = f rs` accordingly. The kernel would unfold arithmetic if it had
to compare it with entries of a list. -/
partial def named (rs : Array Expr) (f : Array Expr → MetaM Expr) (p : Pf) (k : Array Expr → Pf → CompileM Out) (i : Nat := 0) : CompileM Out := do
  if h : i < rs.size then
    bind natE rs[i] fun x q => do
      let q : Pf ← match q with
        | some q => some <$> congrFun1 natE (fun z => f (rs.set! i z)) q
        | none => pure none
      named (rs.set! i x) f (← p.trans q) k (i+1)
  else k rs p

/-! ## The compiler -/

/-- the value of `e` in `Decidable p` is always held as `decOf r h` -/
def decE (p r h : Expr) : Expr := mkApp3 (mkConst ``decOf) p r h

/-- `Eq` in `Prop`, as a proof of `p ↔ …` from `q ↔ …` -/
def iffCongr (p q r : Expr) (pq : Pf) (h : Expr) : Expr :=
  match pq with
  | none => h
  | some pq => mkApp5 (mkConst ``iff_congr') p q r pq h

/-- `P`, if `e : Decidable P` -/
def decisionOf? (e : Expr) : MetaM (Option Expr) := do
  let T ← whnfR (← inferType e)
  return if T.isAppOfArity ``Decidable 1 then some T.appArg! else none

/-- The type of `f args` may depend on `args` if it is `Decidable (P args)`. Then this is `P`, and equations
are about `P args`. Otherwise it is `f`. -/
partial def congrTarget (f : Expr) (args : Array Expr) : MetaM Expr := do
  if (← decisionOf? (mkAppN f args)).isNone then return f
  let rec go (j : Nat) (ty : Expr) (xs : Array Expr) : MetaM Expr := do
    match args[j]? with
    | none => mkLambdaFVars xs (← whnfR ty).appArg!
    | some a =>
      let .forallE n d b _ ← whnf ty | throwError "internal: decision"
      withLocalDeclD n d fun x => do
        -- types and motives stay as they are
        go (j+1) (b.instantiate1 (if ← isTypeFormerType d then a else x)) (xs.push x)
  go 0 (← inferType f) #[]

/-- Is `c` a definition with case distinctions? Every match on a cell doubles the code of what comes after it.
This is not about Lean's library: its functions are small, and the rules need to see their arguments. -/
def branching (c : Name) : MetaM Bool := do
  if let some i := (← getEnv).getModuleIdxFor? c then
    if [`Init, `Std, `Lean].contains ((← getEnv).header.moduleNames[i]!).getRoot then return false
  let some (.defnInfo info) := (← getEnv).find? c | return false
  if info.hints.isAbbrev || (← getMatcherInfo? c).isSome || (← isInstance c) then return false
  let env ← getEnv
  let rec count (e : Expr) (n : Nat) : Nat :=
    if n > 0 then n else match e with
    | .app f a => count a (count f n)
    | .lam _ _ b _ => count b n
    | .letE _ _ v b _ => count b (count v n)
    | .mdata _ b | .proj _ _ b => count b n
    | .const d _ => if d == ``ite || d == ``dite || (Lean.Meta.Match.Extension.getMatcherInfo? env d).isSome then n + 1 else n
    | _ => n
  return count info.value 0 > 0

/-- the code equation of `f`, for these arguments: `(rhs, proof)` -/
def codeEqn? (e : Expr) : CompileM (Option (Expr × Expr)) := do
  let use (pf : Expr) : MetaM (Option (Expr × Expr)) := do
    let (ms, _, ty) ← forallMetaTelescope (← inferType pf)
    let some (_, l, r) := ty.eq? | return none
    let n := l.getAppNumArgs
    let args := e.getAppArgs
    unless n ≤ args.size && l.getAppFn.constName? == e.getAppFn.constName? do return none
    unless ← isDefEq l (mkAppN e.getAppFn (args.extract 0 n)) do return none
    let mut p := mkAppN pf ms
    for a in args.extract n args.size do p ← mkCongrFun p a
    return some (← instantiateMVars (mkAppN r (args.extract n args.size)), ← instantiateMVars p)
  for eqn in (← read).eqns do
    if let some r ← use eqn then return some r
  let .const c _ := e.getAppFn | return none
  let own : CompileM (Expr × Expr) := do
    let info ← getConstInfo c
    let e' ← Core.betaReduce ((info.instantiateValueLevelParams! e.getAppFn.constLevels!).beta e.getAppArgs)
    return (e', ← mkExpectedTypeHint (← mkEqRefl e) (← mkEq e e'))
  if let some eqn := (eqnExt.getState (← getEnv)).find? c then
    if eqn == c then return some (← own)
    if let some r ← use (← mkConstWithFreshMVarLevels eqn) then return some r
  if let some eqn ← getUnfoldEqnFor? c then return ← use (← mkConstWithFreshMVarLevels eqn)
  if (← read).outline && (← branching c) then
    let X := (← read).X
    let T ← inferType e
    let ok ← try discard <| X.enc T; pure true catch _ => pure false
    if ok then return some (← own)
  return none

def funFact (X : Types) (f : Fun) (args res : Array Expr) : MetaM Expr := do
  let mut rs := args.extract f.caps args.size
  let mut vs := args.extract 0 f.caps
  for T in f.args do
    let n ← X.nregs T
    vs := vs.push (← X.decode T (rs.extract 0 n))
    rs := rs.extract n rs.size
  lambdaBoundedTelescope (f.fn.beta vs) f.proofs fun hs call => do
    let eqn ← match f.res with
      | some T => mkEq call (← X.decode T res)
      | none => mkEq (← mkDecide' (← inferType call) call) (bitE res[0]!)
    mkForallFVars hs eqn
where mkDecide' (T inst : Expr) : MetaM Expr := return mkApp2 (mkConst ``Decidable.decide) (← whnfR T).appArg! inst

/-- literals with fewer cells than this are built by the program -/
def smallLiteral : Nat := 6

/-- the registers of `e` if it is a literal with many cells -/
def literal? (e : Expr) : CompileM (Option (Expr × Expr × Array GReg)) := do
  if e.hasFVar || e.hasMVar then return none
  let env ← getEnv
  let mut v := inlineLets e
  if let .const c _ := v then
    let some (.defnInfo info) := env.find? c | return none
    v := inlineLets info.value
  if v.isAppOfArity ``List.toArray 2 then v := mkAppN (mkConst ``Array.mk v.getAppFn.constLevels!) v.getAppArgs
  unless v.getAppFn.constName?.any (env.isConstructor ·) do return none
  let T ← inferType v
  if (← isProp T) || !(← isData T) then return none
  let X := (← read).X
  let some kinds ← try some <$> X.kinds T catch _ => pure none | return none
  unless kinds.contains true do return none
  let some g ← X.ground (← get).notGround T v | return none
  if g.foldl (fun n r => n + r.cells) 0 < smallLiteral then return none
  return some (e, T, g)

/-- Requests a function; returns its position. -/
def request (f : Fun) : CompileM Nat := do
  let fs := (← get).funs
  let main := (← read).main
  let f := { f with loop := main && !f.inline && f.proofs = 0 && f.res.isSome && f.data.isNone }
  for h : i in [0:fs.size] do
    if fs[i].fn == f.fn && (main || !fs[i].loop) then return i
  -- a function that calls itself with ever new functions as arguments
  let head (f : Fun) := f.fn.getLambdaBody.getAppFn
  if f.data.isNone && !f.inline && (fs.filter fun g => head g == head f).size ≥ 64 then
    throwError "`{head f}` is used with too many different functions or types as arguments"
  modify fun s => { s with funs := s.funs.push f }
  return fs.size

/-- The continuation for `f args'`, where `p` proves `f args = f args'`, or the same for `congrTarget`. -/
def Kont.step (k : Kont) (f : Expr) (args args' : Array Expr) (p : Pf) : MetaM Kont := do
  let e := mkAppN f args
  let some P ← decisionOf? e | return k.map p
  let some P' ← decisionOf? (mkAppN f args') | throwError "internal: decision"
  return { final := k.final, run := fun v _ => do
    let a := v.getAppArgs
    let h := iffCongr P P' a[1]! p a[2]!
    k.run (decE P a[1]! h) (some (mkApp4 (mkConst ``decOf_eq) P e a[1]! h)) }

/-- `P = (loop = true)`, if `P` is a bounded quantifier -/
def quantifier? (p : Expr) : MetaM (Option Expr) := do
  let (isAll, n, T, b) ← match p with
    | .forallE n T b _ => pure (true, n, T, b)
    | _ => match_expr p with
      | Exists T q => match q with
        | .lam n _ b _ => pure (false, n, T, b)
        | _ => return none
      | _ => return none
  if !b.hasLooseBVars then return none
  unless (← inferType T).isSort && !(← isProp T) do return none
  let mk (lem : Name) (args : Array Expr) (P : Expr) : MetaM (Option Expr) := do
    let some inst ← (withLocalDecl n .default T fun x => do
      let some i ← trySynthInstance (← mkAppM ``Decidable #[P.beta #[x]]) <&> (·.toOption) | return none
      return some (← mkLambdaFVars #[x] i)) | return none
    return some (mkAppN (mkConst lem) (args ++ #[P, inst]))
  -- the bound, and the rest
  let split : Option (Expr × Expr) := if isAll then
      match b with
      | .forallE _ a c _ => if c.hasLooseBVar 0 then none else some (a, c.lowerLooseBVars 1 1)
      | _ => none
    else match_expr b with
      | And a c => some (a, c)
      | _ => none
  if let some (a, c) := split then
    let P := .lam n T c .default
    let bound (x : Expr) (y : Expr) : Option Expr := if x == .bvar 0 && !y.hasLooseBVars then some y else none
    match_expr a with
    | LT.lt T' _ x y => if T'.isConstOf ``Nat then if let some y := bound x y then return ← mk (if isAll then ``all_lt else ``any_lt) #[y] P
    | LE.le T' _ x y => if T'.isConstOf ``Nat then if let some y := bound x y then return ← mk (if isAll then ``all_le else ``any_le) #[y] P
    | Membership.mem _ L _ l x =>
      if L.isAppOf ``List then if let some l := bound x l then return ← mk (if isAll then ``all_mem else ``any_mem) #[T, l] P
    | _ => pure ()
  match_expr (← whnfR T) with
  | Fin m =>
    let some i ← trySynthInstance (← mkAppM ``NeZero #[m]) <&> (·.toOption) | return none
    mk (if isAll then ``all_fin else ``any_fin) #[m, i] (.lam n T b .default)
  | _ => return none

mutual

partial def compile (e : Expr) (k : Kont) : CompileM Out := do
  tick
  let e := e.consumeMData
  if let some (f, raw) := k.raw then
    -- the end of a loop
    if (e.find? (·.isConstOf f)).isNone then
      let s ← get
      try return ← compileCore e k
      catch ex =>
        if ex.isRuntime || (match ex with | .internal .. => true | _ => false) then throw ex
        trace[tally] "returning a term as it is, because {ex.toMessageData}"
        set s
        return ← raw e none
  if let some (v, T, g) ← literal? e then
    needCode
    let X := (← read).X
    X.check
    let n ← X.nregs T
    let F : Fun := { fn := v, caps := 0, args := #[], proofs := 0, res := some T, nargs := 0, nres := n, loop := false, data := some g }
    let idx ← request F
    return ← site idx (1 + n) (.call idx []) (fun ys => funFact X F #[] (ys.toArray.extract 1 (1+n))) fun ys hy => do
      k.run (← X.decode T (ys.toArray.extract 1 (1+n))) (some hy)
  compileCore e k

partial def compileCore (e : Expr) (k : Kont) : CompileM Out := do
  match e with
  | .letE n t v b _ =>
    if (← isData t) && b.hasLooseBVars then
      if (← decisionOf? e).isSome then compile (mkApp (.lam n t b .default) v) k else
      subst t v b (fun x => b.instantiate1 x) k
    else
      compile (b.instantiate1 v) k
  | .fvar _ =>
    if (← read).env.contains e then k.run e none else throwError "unexpected variable `{e}`"
  | .lit (.natVal _) => k.run e none
  | .lit (.strVal s) =>
    let cs := s.toList.foldr (fun c l => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Char) (mkApp (mkConst ``Char.ofNat) (lit c.toNat)) l) (mkApp (mkConst ``List.nil [0]) (mkConst ``Char))
    -- the kernel sees string literals like this, too
    let e' := mkApp (mkConst ``String.ofList) cs
    let pf ← mkExpectedTypeHint (← mkEqRefl e') (← mkEq e e')
    compile e' (k.map (some pf))
  | .proj S i s => compileProj e S i s k
  | .app .. | .const .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .lam _ t b _ =>
      let rest := args.extract 1 args.size
      if (← isData t) && b.hasLooseBVars then
        if (← decisionOf? e).isSome then
          -- what is decided may depend on the first argument
          return ← compileArgs (← congrTarget f args) args [0] (named := occurs b > 1) fun args' p => do
            compile (mkAppN (b.instantiate1 args'[0]!) (args'.extract 1 args'.size)) (← k.step f args args' p)
        if ← rest.anyM fun a => isProof a then
          -- the proofs may be about the first argument
          return ← compileArgs f args [0] (named := true) fun args' p => do
            compile (mkAppN (b.instantiate1 args'[0]!) (args'.extract 1 args'.size)) (k.map p)
        subst t args[0]! b (fun x => mkAppN (b.instantiate1 x) rest) k
      else compile (mkAppN (b.instantiate1 args[0]!) rest) k
    | .letE _ t v b _ => compile (.letE `x t v (mkAppN b (args.map (·.liftLooseBVars 0 1))) false) k
    | .const c us => compileConst e c us args k
    | .mdata _ f => compile (mkAppN f args) k
    | .proj S i s =>
      -- a function inside a structure, usually a class
      let some f' ← reduceProj? S i s | throwError "this term is not supported:{indentExpr e}"
      compile (mkAppN f' args) k
    | _ => throwError "this term is not supported:{indentExpr e}"
  | _ => throwError "this term is not supported:{indentExpr e}"

partial def reduceProj? (S : Name) (i : Nat) (s : Expr) : MetaM (Option Expr) := do
  let s ← whnfD s
  let .const c _ := s.getAppFn | return none
  let some (.ctorInfo info) := (← getEnv).find? c | return none
  if info.induct != S then return none
  return s.getAppArgs[info.numParams + i]?

/-- compiles `v`, then `e' x` for its value `x`, where `b` shows how often `x` occurs -/
partial def subst (T v b : Expr) (e' : Expr → Expr) (k : Kont) : CompileM Out := do
  compile v { run := fun v p => do
    if occurs b ≤ 1 then compile (e' v) (k.map (← p.congr T e'))
    else bind T v fun v q => do compile (e' v) (k.map (← (← p.trans q).congr T e')) }

partial def compileProj (e : Expr) (S : Name) (i : Nat) (s : Expr) (k : Kont) : CompileM Out := do
  let T ← inferType s
  if S == ``Decidable && i = 0 then
    return ← compile (mkApp2 (mkConst ``Decidable.decide) (← whnfR T).appArg! s) k
  unless ← isData T do
    let some e' ← reduceProj? S i s | throwError "this term is not supported:{indentExpr e}"
    return ← compile e' k
  compile s { run := fun v p => do
    let (v, p) ← viewCases v p
    let p ← p.congr T fun z => .proj S i z
    let v ← toCtor v
    let some a := v.getAppArgs[(← getConstInfoCtor v.getAppFn.constName!).numParams + i]? | throwError "internal: projection"
    compile a (k.map p) }

/-- a value that is held through a view, as a constructor application -/
partial def viewCases (v : Expr) (p : Pf) : CompileM (Expr × Pf) := do
  let some c := v.getAppFn.constName? | return (v, p)
  unless (viewExt.getState (← getEnv)).any fun _ f => f == c do return (v, p)
  unless (← getEnv).contains (c ++ `cases) do throwError "cannot take apart{indentExpr v}\nThere is no theorem `{c ++ `cases}`."
  let h ← mkAppM (c ++ `cases) #[v.appArg!]
  let some (_, _, r) := (← inferType h).eq? | throwError "`{c ++ `cases}` is not an equation"
  return (r, ← p.trans (some h))

/-- a value as a constructor application, up to unfolding -/
partial def toCtor (v : Expr) : MetaM Expr := do
  if ← isConstructorApp v then return v
  let v' ← whnfD v
  let .const c _ := v'.getAppFn | throwError "cannot take apart{indentExpr v}"
  unless (← getEnv).isConstructor c do throwError "cannot take apart{indentExpr v}"
  return v'

/-- Compiles the arguments at positions `is`, and passes on the changed application. -/
partial def compileArgs (f : Expr) (args : Array Expr) (is : List Nat) (k : Array Expr → Pf → CompileM Out) (named : Bool := false) (p : Pf := none) :
    CompileM Out := do
  match is with
  | [] => k args p
  | i :: is =>
    let T ← inferType args[i]!
    compile args[i]! { run := fun v q => do
      let next (v : Expr) (q : Pf) : CompileM Out := do
        let (args, q) ← congrAt f args i v q
        compileArgs f args is k named (← p.trans q)
      if named then bind T v fun v q' => do next v (← q.trans q') else next v q }

/-- a case distinction on `r % 2 = 1`; both cases compile `e` -/
partial def split (r e : Expr) (k : Kont) (pos neg : Expr → Kont → CompileM Out) : CompileM Out := do
  if let some n ← natVal? r then
    return ← if n % 2 = 1 then pos (oddProof n) k else neg (oddProof n) k
  if (← read).pure || !k.final then
    if let some (v, p) ← tryPure (join r e pos neg) then return ← k.run v p
    needCode
  if (← read).outline && !k.final then
    if let some o ← ownTable? e k then return o
  branch r (pos · k) (neg · k)

/-- Gives `e` a table, so that what `k` does with it is compiled only once. -/
partial def ownTable? (e : Expr) (k : Kont) : CompileM (Option Out) := do
  let ctx ← read
  let X := ctx.X
  let e ← instantiateMVars e
  let T ← whnfR (← inferType e)
  let isDec := T.isAppOfArity ``Decidable 1
  let nres ← if isDec then pure 1 else
    if T.hasFVar then return none
    try X.nregs T catch _ => return none
  -- the registers and hypotheses that `e` uses
  let mut todo := (collectFVars {} e).fvarIds.toList
  let mut (regs, hyps) : Array Expr × Array Expr := (#[], #[])
  while !todo.isEmpty do
    let x := mkFVar todo.head!
    todo := todo.tail!
    if x == X.hd || regs.contains x || hyps.contains x then continue
    if ctx.env.contains x then regs := regs.push x else
      let t ← instantiateMVars (← inferType x)
      unless ← isProp t do return none
      hyps := hyps.push x
      todo := (collectFVars {} t).fvarIds.toList ++ todo
  if regs.isEmpty && !ctx.main then return none
  let order (xs : Array Expr) : MetaM (Array Expr) := do
    let ys ← xs.mapM fun x => return ((← x.fvarId!.getDecl).index, x)
    return (ys.qsort (·.1 < ·.1)).map (·.2)
  regs ← order regs
  hyps ← order hyps
  let F : Fun := { fn := ← mkLambdaFVars (regs ++ hyps) e, caps := 0, args := regs.map fun _ => natE, proofs := hyps.size,
                   res := if isDec then none else some T, nargs := regs.size, nres, loop := false, inline := true }
  return some (← callTable F regs e hyps k)

/-- the value of `e = F regs proofs`, from the table of `F` -/
partial def callTable (F : Fun) (regs : Array Expr) (e : Expr) (proofs : Array Expr) (k : Kont) : CompileM Out := do
  let X := (← read).X
  let idx ← request F
  let exps ← regs.toList.mapM reify
  let n := 1 + regs.size
  site idx (n + F.nres) (.call idx exps) (fun ys => funFact X F (ys.toArray.extract 1 n) (ys.toArray.extract n ys.length)) fun ys hy => do
    let as := ys.toArray.extract 1 n
    let out := ys.toArray.extract n ys.length
    sameAll as regs fun hs => do
      -- rewrite the fact to these arguments
      let mut fact := hy
      let mut cur := as
      for j in [0:as.size] do
        let g ← withLocalDeclD `z natE fun z => do mkLambdaFVars #[z] (← funFact X F (cur.set! j z) out)
        fact ← mkEqMP (← mkCongrArg g hs[j]!) fact
        cur := cur.set! j regs[j]!
      fact := mkAppN fact proofs
      match F.res with
      | none =>
        let P := (← whnfR (← inferType e)).appArg!
        let h := mkAppN (mkConst ``iff_decide) #[P, e, out[0]!, fact]
        k.run (decE P out[0]! h) (some (mkApp4 (mkConst ``decOf_eq) P e out[0]! h))
      | some T => k.run (← X.decode T out) (some fact)

/-- both cases without control flow -/
partial def join (r e : Expr) (pos neg : Expr → Kont → CompileM Out) : CompileM (Expr × Pf) := do
  let T ← whnfR (← inferType e)
  let side (ty : Expr) (f : Expr → Kont → CompileM Out) : CompileM (Expr × Expr) :=
    withLocalDeclD `h ty fun h => do
      let (v, p) ← pureRun (f h)
      return (v, ← mkLambdaFVars #[h] (← if T.isAppOf ``Decidable then pure v.appArg! else p.get e))
  let (v1, p1) ← side (isOdd r) pos
  let (v2, p2) ← side (notE (isOdd r)) neg
  if T.isAppOf ``Decidable then
    let x := v1.getAppArgs[1]!
    let y := v2.getAppArgs[1]!
    let P := T.appArg!
    let h := mkAppN (mkConst ``sel_iff) #[P, r, x, y, p1, p2]
    return (decE P (selE r x y) h, some (mkApp4 (mkConst ``decOf_eq) P e (selE r x y) h))
  let rs1 ← regsOf T v1
  let rs2 ← regsOf T v2
  if rs1.isEmpty then impure
  let d ← decodeList T rs1.size
  let rfl' := mkApp2 (mkConst ``Eq.refl [1]) natE (lit rs1.size)
  let pf := mkAppN (mkConst ``sel_of) #[T, e, r, d, natList rs1.toList, natList rs2.toList, rfl', p1, p2]
  let v ← (← read).X.decode T (rs1.zipWith (selE r · ·) rs2)
  return (v, some (← mkExpectedTypeHint pf (← mkEq e v)))

partial def compileConst (e : Expr) (c : Name) (us : List Level) (args : Array Expr) (k : Kont) : CompileM Out := do
  let X := (← read).X
  let f := e.getAppFn
  let T ← whnfR (← inferType e)
  -- decisions
  if T.isAppOfArity ``Decidable 1 then
    if let some r ← compileDecision e c args T.appArg! k then return r
  -- values
  if let some n ← natLit? e then
    if ← isDefEq T natE then return ← k.run (lit n) none
  let bin (op : Expr → Expr → Expr) (i : Nat) : CompileM Out :=
    compileArgs f args [i, i+1] fun args p => do
      let v := op args[i]! args[i+1]!
      match ← natVal? v with
      | some n => k.run (lit n) p
      | none => k.run v p
  let rule (lem : Name) (rhs : Expr) (n : Nat := 2) : CompileM Out :=
    compile rhs (k.map (some (mkAppN (mkConst lem) (args.extract (args.size - n) args.size))))
  let isNat (T : Expr) : MetaM Bool := return (← whnfD T).isConstOf ``Nat
  if args.size = 6 && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HAnd.hAnd, ``HOr.hOr, ``HXor.hXor].contains c then
    if (← isNat args[0]!) && (← isNat args[1]!) then
      let op := mkAppN f (args.extract 0 4)
      return ← bin (mkApp2 op · ·) 4
  if c == ``HPow.hPow && args.size = 6 then
    if (← isNat args[0]!) && (← isNat args[1]!) then
      return ← compileArgs f args [4, 5] (named := true) fun args p => do
        let (a, b) := (args[4]!, args[5]!)
        let k := k.map p
        let pow (n : Nat) := mkApp6 f args[0]! args[1]! args[2]! args[3]! a (lit n)
        let sq (n : Nat) := mkApp (mkConst ``sq) (pow n)
        match ← natVal? b with
        | some n =>
          if let some x ← natVal? a then if n * bitLen x < 100000 then return ← k.run (lit (x^n)) none
          if n = 0 then k.run (lit 1) (some (mkApp (mkConst ``pow_lit_zero) a))
          else if n = 1 then k.run a (some (mkApp (mkConst ``pow_lit_one) a))
          else if n % 2 = 0 then compile (sq (n/2)) (k.map (some (mkApp2 (mkConst ``pow_lit_even) a (lit (n/2)))))
          else compile (natOp ``HMul.hMul ``instHMul ``instMulNat (sq (n/2)) a) (k.map (some (mkApp2 (mkConst ``pow_lit_odd) a (lit (n/2)))))
        | none => compile (mkApp2 (mkConst ``Tally.pow) a b) (k.map (some (mkApp2 (mkConst ``pow_eq) a b)))
  match c, args.size with
  | ``Nat.add, 2 => return ← compile (addE args[0]! args[1]!) k
  | ``Nat.sub, 2 => return ← compile (subE args[0]! args[1]!) k
  | ``Nat.mul, 2 => return ← compile (natOp ``HMul.hMul ``instHMul ``instMulNat args[0]! args[1]!) k
  | ``Nat.div, 2 => return ← compile (natOp ``HDiv.hDiv ``instHDiv ``Nat.instDiv args[0]! args[1]!) k
  | ``Nat.mod, 2 => return ← compile (modE args[0]! args[1]!) k
  | ``Nat.succ, 1 => return ← compile (addE args[0]! (lit 1)) k
  | ``Nat.pred, 1 => return ← compile (subE args[0]! (lit 1)) k
  | ``Nat.zero, 0 => return ← k.run (lit 0) none
  | ``Nat.land, 2 => return ← compile (andE args[0]! args[1]!) k
  | ``Nat.lor, 2 => return ← compile (orE args[0]! args[1]!) k
  | ``Nat.xor, 2 => return ← compile (xorE args[0]! args[1]!) k
  | ``leN, 2 | ``eqN, 2 => return ← bin (mkApp2 f · ·) 0
  | ``selN, 3 => return ← compileArgs f args [0, 1, 2] fun args p => k.run (mkAppN f args) p
  | ``bit, 1 | ``decInt, 2 | ``Char.ofNat, 1 =>
    return ← compileArgs f args (List.range args.size) fun args p => k.run (mkAppN f args) p
  | ``ptr, 5 | ``dec, 3 => return ← k.run e none
  | ``Nat.beq, 2 => return ← rule ``natBeq (bitE (eqE args[0]! args[1]!))
  | ``Nat.ble, 2 => return ← rule ``natBle (bitE (leE args[0]! args[1]!))
  | ``ite, n | ``dite, n =>
    if n ≥ 5 then
      let rest := args.extract 5 n
      let (l1, l2) := if c == ``ite then (``ite_t, ``ite_f) else (``dite_t, ``dite_f)
      let u ← getLevel args[0]!
      return ← compileCond args[1]! (some args[2]!) fun r h => do
        let side (lem : Name) (h1 : Expr) (a : Expr) (k : Kont) : CompileM Out := do
          let pf ← mkAppOptM lem #[args[1]!, args[2]!, args[0]!, r, args[3]!, args[4]!, h, h1]
          let _ := u
          let some (_, _, rhs) := (← inferType pf).eq? | throwError "internal: ite"
          let _ := a
          let p : Pf ← Pf.congr (some pf) args[0]! fun z => mkAppN z rest
          compile (mkAppN rhs rest) (k.map p)
        split r e k (fun h1 k => side l1 h1 args[3]! k) (fun h1 k => side l2 h1 args[4]! k)
  | ``cond, 4 =>
    return ← compileArgs f args [1] fun args' p => do
      let r := (← regsOf boolE args'[1]!)[0]!
      let e' ← mkAppM ``cond #[bitE r, args[2]!, args[3]!]
      let k := k.map p
      split r e' k (fun h k => do compile args[2]! (k.map (some (← mkAppOptM ``cond_t #[args[0]!, r, args[2]!, args[3]!, h]))))
        (fun h k => do compile args[3]! (k.map (some (← mkAppOptM ``cond_f #[args[0]!, r, args[2]!, args[3]!, h]))))
  | ``not, 1 => return ← compileArgs f args [0] fun args p => do
      let r := (← regsOf boolE args[0]!)[0]!
      k.run (bitE (← foldNat (xorE r (lit 1)))) (← p.trans (some (mkApp (mkConst ``not_bit) r)))
  | ``and, 2 | ``or, 2 => return ← compileArgs f args [0] fun args p => do
      let isAnd := c == ``and
      let r := (← regsOf boolE args[0]!)[0]!
      let b := args[1]!
      let k := k.map p
      if (← natVal? r).isNone then
        if let some (v, q) ← tryPure (pureRun (compile b)) then
          let s := (← regsOf boolE v)[0]!
          let q ← q.congr boolE (mkApp2 f (bitE r) ·)
          let q ← q.trans (some (mkApp2 (mkConst (if isAnd then ``and_bit else ``or_bit)) r s))
          return ← k.run (bitE ((if isAnd then andE else orE) r s)) q
      let pf (lem : Name) (h : Expr) : Pf := some (mkApp3 (mkConst lem) r b h)
      if isAnd then split r (mkApp2 f (bitE r) b) k (fun h k => compile b (k.map (pf ``and_bit_true h))) (fun h k => k.run (bitE (lit 0)) (pf ``and_bit_false h))
      else split r (mkApp2 f (bitE r) b) k (fun h k => k.run (bitE (lit 1)) (pf ``or_bit_true h)) (fun h k => compile b (k.map (pf ``or_bit_false h)))
  | ``Decidable.decide, 2 =>
    return ← compileCond args[0]! (some args[1]!) fun r h => k.run (bitE r) (some (mkApp4 (mkConst ``decide_bit) args[0]! args[1]! r h))
  | ``Eq.rec, n | ``Eq.ndrec, n =>
    if n ≥ 6 then
      -- a cast between equal types
      let some (R, m) ← constMotive args | throwError "this cast is not supported:{indentExpr e}"
      let rest := args.extract 6 n
      if T.isAppOfArity ``Decidable 1 then
        -- the decided proposition may change; `pq : P = P0`
        let P := T.appArg!
        let some P0 ← decisionOf? (mkAppN m rest) | throwError "this cast is not supported:{indentExpr e}"
        let motive ← withLocalDeclD `x args[0]! fun x => do withLocalDeclD `h (← mkEq args[1]! x) fun h => do
          let ty ← instantiateForall (args[2]!.beta (if c == ``Eq.rec then #[x, h] else #[x])) rest
          mkLambdaFVars #[x, h] (← mkEq (← whnfR ty).appArg! P0)
        let pq ← mkAppOptM ``Eq.rec #[args[0]!, args[1]!, motive, ← mkEqRefl P0, args[4]!, args[5]!]
        return ← compile (mkAppN m rest) { final := k.final, run := fun v _ => do
          let r := v.getAppArgs[1]!
          let h := iffCongr P P0 r (some pq) v.getAppArgs[2]!
          k.run (decE P r h) (some (mkApp4 (mkConst ``decOf_eq) P e r h)) }
      let pf ← mkAppOptM ``eqRec_const #[args[0]!, args[1]!, args[4]!, R, m, args[5]!]
      let p : Pf ← Pf.congr (some pf) R fun z => mkAppN z rest
      return ← compile (mkAppN m rest) (k.map p)
  | ``False.elim, _ | ``False.rec, _ | ``False.casesOn, _ | ``absurd, _ | ``Empty.casesOn, _ => return ← unreachable e T k
  | ``Array.mk, 2 | ``String.ofList, 1 => pure ()
  | _, _ => pure ()
  -- constructors
  if let some (.ctorInfo info) := (← getEnv).find? c then
    if args.size = info.numParams + info.numFields && !((← X.enc T) matches .scalar .. | .int | .view ..) then
      return ← compileArgs f args ((List.range info.numFields).map (· + info.numParams)) fun args p => k.run (mkAppN f args) p
  -- values of types with a view
  if args.size ≥ 1 then
    if (viewExt.getState (← getEnv)).any fun _ f => f == c then
      if let .view .. ← X.enc T then
        return ← compileArgs f args [args.size - 1] fun args p => k.run (mkAppN f args) p
  -- scalars
  if args.size ≥ 1 then
    if let some enc ← (try some <$> X.enc T catch _ => pure none) then
      if let .scalar g m := enc then
        if g == e.appFn! || (e.appFn!.getAppFn == g.getAppFn && args.size = g.getAppNumArgs + 1) then
          -- keep the register below the bound
          return ← compileArgs f args [args.size - 1] fun args p => do
            let r := args.back!
            if let some n ← natVal? r then
              if n < ((← natLit? m).getD 0) then return ← k.run (mkApp g (lit n)) p
            if let some (e', q) ← applyRule? (mkAppN f args) X.default then
              return ← k.run e' (← p.trans (some q))
            k.run (mkApp g r) p
  if c.isStr && c.getString! == "casesOn" then
    if let some (.inductInfo info) := (← getEnv).find? c.getPrefix then
      return ← compileCases e f args info k
  if let some (.recInfo info) := (← getEnv).find? c then
    if let some (e', p) ← recToCases e info then return ← compile e' (k.map p)
  if let some info ← getMatcherInfo? c then
    let first := info.numParams + 1
    let is ← ((List.range info.numDiscrs).map (· + first)).filterM fun i => do isData (← inferType args[i]!)
    return ← compileArgs (← congrTarget f args) args is (named := true) fun args' p => do
      compile (← unfold (mkAppN f args')) (← k.step f args args' p)
  -- library functions
  if let some r ← compileRule f args k then return r
  if let some info ← getProjectionFnInfo? c then
    if args.size > info.numParams then
      if info.fromClass then
        let inst ← whnfInst args[info.numParams]!
        if ← isConstructorApp inst then
          let g := inst.getAppArgs[info.numParams + info.i]!
          return ← compile (mkAppN g (args.extract (info.numParams + 1) args.size)).headBeta k
      else
        let S ← inferType args[info.numParams]!
        let .const S _ := (← whnfD S).getAppFn | throwError "internal: projection"
        return ← compile (mkAppN (.proj S info.i args[info.numParams]!) (args.extract (info.numParams + 1) args.size)) k
  -- recursive functions
  if (← codeEqn? e).isSome then return ← compileCall e c us args k
  -- other definitions
  let is ← (List.range args.size).filterM fun i => do isData (← inferType args[i]!)
  match (← getEnv).find? c with
  | some (.defnInfo _) =>
    compileArgs (← congrTarget f args) args is fun args' p => do compile (← unfold (mkAppN f args')) (← k.step f args args' p)
  | _ => throwError "`{c}` is not supported"
where
  /-- `I.rec` as `I.casesOn`, if it does not use induction hypotheses. `match` with a case for everything else
  is compiled to `I.rec` with one more argument, a function for the other cases. -/
  recToCases (e : Expr) (info : RecursorVal) : MetaM (Option (Expr × Pf)) := do
    let args := e.getAppArgs
    if info.numMotives != 1 || args.size ≤ info.getMajorIdx then return none
    let some (.inductInfo ind) := (← getEnv).find? info.getMajorInduct | return none
    let .const _ us := e.getAppFn | return none
    let motive := args[info.numParams]!
    -- numbers of fields and induction hypotheses, from the type with a variable as motive
    let counts ← forallBoundedTelescope info.type (some (info.numParams + 1 + info.numMinors)) fun xs _ =>
      (xs.extract (info.numParams + 1) xs.size).mapM fun x => do forallTelescope (← inferType x) fun ys _ => return ys.size
    -- the alternatives, applied to `more`
    let alts (more : Option Expr) : MetaM (Option (Array Expr)) := do
      let mut alts := #[]
      for r in info.rules, j in [0:info.rules.length] do
        let minor := args[info.numParams + 1 + j]!
        let some alt ← forallBoundedTelescope (← inferType minor) (some counts[j]!) fun xs T => do
          let body ← match more with
            | none => pure (minor.beta xs)
            | some other =>
              let .forallE _ H _ _ ← whnfCore T | return none
              pure (mkApp (minor.beta xs) (.lam `h H.bindingDomain! other .default)).headBeta
          let body ← Core.betaReduce body
          if (xs.extract r.nfields xs.size).any fun x => body.containsFVar x.fvarId! then return none
          return some (← mkLambdaFVars (xs.extract 0 r.nfields) body) | return none
        alts := alts.push alt
      return some alts
    let first := info.getMajorIdx + 1
    let cases (us : List Level) (motive : Expr) (major : Array Expr) (alts : Array Expr) : Expr :=
      mkAppN (mkConst (ind.name ++ `casesOn) us) (args.extract 0 info.numParams ++ #[motive] ++ major ++ alts)
    -- the case with a function for everything else
    if info.numIndices = 0 && args.size > first then
      let extra := args[first]!
      let T ← inferType args[first-1]!
      let other ← withLocalDeclD `t T fun t => do
        let .forallE _ H R _ ← whnfCore (motive.beta #[t]) | return none
        let .forallE _ H _ _ ← whnfCore H | return none
        let R ← Core.betaReduce R
        if R.hasLooseBVars || R.containsFVar t.fvarId! || !(← isProp H) then return none
        let .lam _ _ body _ := extra.eta | return none
        if body.hasLooseBVars then return none
        return some (H.abstract #[t], R, body)
      if let some (H, R, other) := other then
        let some as ← alts (some other) | return none
        let v ← getLevel R
        let us' := v :: us.tail!
        let new (t : Expr) := cases us' (.lam `t T R .default) #[t] as
        let old (t : Expr) := mkApp (mkAppN e.getAppFn (args.set! (first-1) t |>.extract 0 first)) (.lam `h (H.instantiate1 t) other .default)
        let t := args[first-1]!
        let goal ← withLocalDeclD `t T fun t => do mkLambdaFVars #[t] (← mkEq (old t) (new t))
        let mut rfls := #[]
        for c in ind.ctors do
          let C := mkAppN (mkConst c (if us.length > ind.levelParams.length then us.tail! else us)) (args.extract 0 info.numParams)
          rfls := rfls.push (← forallTelescope (← inferType C) fun xs _ => do mkLambdaFVars xs (← mkEqRefl (new (mkAppN C xs))))
        let pf := cases (.zero :: us.tail!) goal #[t] rfls
        let rest := args.extract (first+1) args.size
        let p : Pf ← Pf.congr (some pf) R fun z => mkAppN z rest
        return some (mkAppN (new t) rest, p)
    let some as ← alts none | return none
    return some (mkAppN (cases us motive (args.extract info.getFirstIndexIdx first) as) (args.extract first args.size), none)
  foldNat (e : Expr) : MetaM Expr := return match ← natVal? e with | some n => lit n | none => e
  constMotive (args : Array Expr) : CompileM (Option (Expr × Expr)) := do
    let R := (← inferType args[3]!)
    return some (R, args[3]!)
  whnfInst (inst : Expr) : MetaM Expr := do
    let i ← withReducibleAndInstances (whnf inst)
    if ← isConstructorApp i then return i else whnfD inst

partial def unfold (e : Expr) : MetaM Expr := do
  let .const c us := e.getAppFn | throwError "internal: unfold"
  let info ← getConstInfo c
  return mkAppN (info.instantiateValueLevelParams! us) e.getAppArgs

partial def piDomains : Expr → List Expr
  | .forallE _ d b _ => d.cleanupAnnotations :: piDomains b
  | _ => []

partial def compileRule (f : Expr) (args : Array Expr) (k : Kont) : CompileM (Option Out) := do
  -- is there any rule for this function?
  unless ← hasRules f.constName! do return none
  let X := (← read).X
  -- arguments that registers cannot hold stay as they are
  let doms := piDomains (← inferType f)
  let is ← (List.range args.size).filterM fun i => do
    -- the type of a loop body can depend on the range
    for d in doms.drop (i+1), j in [i+1:args.size] do
      if d.hasLooseBVar (j-i-1) && !(← isProof args[j]!) then return false
    let T ← inferType args[i]!
    if ← isData T then try discard <| X.enc T; return true catch _ => return false else return false
  let s ← get
  let found ← IO.mkRef false
  try
    let o ← compileArgs f args is fun args p => do
      let e' := mkAppN f args
      let some (r, q) ← applyRule? e' (← read).X.default | throwError "no rule applies"
      found.set true
      compile r (k.map (← p.trans (some q)))
    return some o
  catch ex =>
    if ← found.get then throw ex
    if let .internal .. := ex then throw ex
    trace[tally.rules] "no rule for{indentExpr (mkAppN f args)}\nbecause {ex.toMessageData}"
    set s
    return none

partial def unreachable (e T : Expr) (k : Kont) : CompileM Out := do
  -- `e` contains a proof of `False`
  let args := e.getAppArgs
  let h ← match e.getAppFn.constName! with
    | ``absurd => return ← go (mkApp args[3]! args[2]!)
    | ``Empty.casesOn => throwError "`Empty.casesOn` is not supported"
    | ``False.elim => pure args[1]!
    | _ => match ← args.findM? fun a => do isDefEq (← inferType a) (mkConst ``False) with
      | some a => pure a
      | none => throwError "internal: no proof of `False`"
  go h
where go (h : Expr) : CompileM Out := do
  let X := (← read).X
  let v ← X.decode T (Array.replicate (← X.nregs T) (lit 0))
  k.run v (some (← mkFalseElim (← mkEq e v) h))

partial def compileCases (e f : Expr) (args : Array Expr) (info : InductiveVal) (k : Kont) : CompileM Out := do
  let i := info.numParams + 1 + info.numIndices
  let some major := args[i]? | throwError "partial application:{indentExpr e}"
  let S ← whnfR (← inferType major)
  let first := i + 1
  if ← isProp S then
    -- a proof: only possible if there is one constructor at most
    if info.name == ``False then return ← unreachable e (← inferType e) k
    if info.name == ``Eq then
      let R ← inferType args[first]!
      -- `Eq.casesOn h alt`
      let pf ← mkAppOptM ``eqRec_const #[args[0]!, args[1]!, args[3]!, R, args[first]!, major]
      let rest := args.extract (first+1) args.size
      let p : Pf ← Pf.congr (some pf) R fun z => mkAppN z rest
      return ← compile (mkAppN args[first]! rest) (k.map p)
    if info.ctors.length = 1 && info.numIndices = 0 then
      -- `major` equals `⟨major.1, …⟩` by proof irrelevance
      let C ← getConstInfoCtor info.ctors[0]!
      let .const _ us ← pure (← whnfD S).getAppFn | throwError "internal: proof"
      let fields := (List.range C.numFields).toArray.map fun j => Expr.proj info.name j major
      let major' := mkAppN (mkConst C.name us) ((← whnfD S).getAppArgs.extract 0 info.numParams ++ fields)
      let e' := mkAppN args[first]! (fields ++ args.extract (first+1) args.size)
      let pf ← mkExpectedTypeHint (← mkEqRefl (mkAppN f (args.set! i major'))) (← mkEq e e')
      return ← compile e' (k.map (some pf))
    throwError "this case distinction on a proof is not supported:{indentExpr e}"
  -- continue in the alternative for constructor `j`, with `q : v = C fields`
  let alt (args : Array Expr) (j : Nat) (v : Expr) (q : Pf) (k : Kont) : CompileM Out := do
    let (args', q) ← congrAt (← congrTarget f args) args i v q
    let k ← k.step f args args' q
    let args := args'
    let C ← getConstInfoCtor info.ctors[j]!
    let fields := v.getAppArgs.extract C.numParams (C.numParams + C.numFields)
    compile (mkAppN args[first + j]! (fields ++ args.extract (first + info.ctors.length) args.size)) k
  if S.isAppOfArity ``Decidable 1 then
    return ← compile major { run := fun v p => do
      let (args', p) ← congrAt (← congrTarget f args) args i v p
      let k ← k.step f args args' p
      -- a `Bool` and a proof
      let P := v.getAppArgs[0]!
      let w := mkApp3 (mkConst ``Decidable.intro) P (mkApp2 (mkConst ``Decidable.decide) P v) (.proj ``Decidable 1 v)
      alt args' 0 w none k }
  compile major { run := fun v p => do
    let (v, p) ← viewCases v p
    let (args', p) ← congrAt (← congrTarget f args) args i v p
    let k ← k.step f args args' p
    let args := args'
    let e := mkAppN f args
    if S.isConstOf ``Nat || (← whnfD S).isConstOf ``Nat then
      if let some n ← natVal? v then
        return ← if n = 0 then alt args 0 (mkConst ``Nat.zero) none k else alt args 1 (mkApp (mkConst ``Nat.succ) (lit (n-1))) none k
      if let some (a, n) ← addLit? v then
        return ← alt args 1 (mkApp (mkConst ``Nat.succ) (if n = 1 then a else addE a (lit (n-1)))) none k
      return ← split (eqE v (lit 0)) e k (fun h k => alt args 0 (mkConst ``Nat.zero) (some (mkApp2 (mkConst ``nat_zero) v h)) k)
        (fun h k => alt args 1 (mkApp (mkConst ``Nat.succ) (subE v (lit 1))) (some (mkApp2 (mkConst ``nat_succ) v h)) k)
    if ← isConstructorApp v then
      let some j := info.ctors.idxOf? v.getAppFn.constName! | throwError "internal: unknown constructor"
      return ← alt args j v none k
    if v.isAppOf ``bit then
      return ← split v.appArg! e k (fun h k => alt args 1 (mkConst ``true) (some (mkApp2 (mkConst ``bit_true) v.appArg! h)) k)
        (fun h k => alt args 0 (mkConst ``false) (some (mkApp2 (mkConst ``bit_false) v.appArg! h)) k)
    if v.isAppOf ``dec then return ← sumCases args S v e alt k
    if v.isAppOf ``ptr then return ← ptrCases args v e alt k
    if v.isAppOf ``decInt then
      let r ← mkAppM `Tally.intNeg #[v.appFn!.appArg!, v.appArg!]
      let (rp, rn) := (mkApp2 (mkConst `Tally.decInt_neg) v.appFn!.appArg! v.appArg!, mkApp2 (mkConst `Tally.decInt_nonneg) v.appFn!.appArg! v.appArg!)
      -- `r` only has to be unfolded
      return ← compile r { run := fun r _ => do
        split r e k (fun h k => intAlt args 1 (mkApp rp h) alt k) (fun h k => intAlt args 0 (mkApp rn h) alt k) }
    let v' ← toCtor v
    let some j := info.ctors.idxOf? v'.getAppFn.constName! | throwError "internal: unknown constructor"
    alt args j v' none k }
where
  addLit? (v : Expr) : MetaM (Option (Expr × Nat)) := do
    let_expr HAdd.hAdd _ _ _ _ a b := v | return none
    match ← natVal? b with
    | some n => return if n > 0 then some (a, n) else none
    | none => return none
  intAlt (args : Array Expr) (j : Nat) (pf : Expr) (alt : Array Expr → Nat → Expr → Pf → Kont → CompileM Out) (k : Kont) : CompileM Out := do
    let some (_, _, r) := (← inferType pf).eq? | throwError "internal: sign"
    alt args j r (some pf) k
  sumCases (args : Array Expr) (S v e : Expr) (alt : Array Expr → Nat → Expr → Pf → Kont → CompileM Out) (k : Kont) : CompileM Out := do
    let X := (← read).X
    let .sum ctors _ ← X.enc S | throwError "internal: not a sum"
    let rs ← regsOf S v
    let t := rs[0]!
    let vals ← ctors.mapM fun (c, fields, pos) => return mkAppN c (← X.decodeFields X.ptrVal fields (pos.map fun p => rs[p+1]!))
    -- the rest of the case distinction from constructor `j` on; `p : v = rest`
    let rec go (j : Nat) (p : Pf) (k : Kont) : CompileM Out := do
      if j + 1 = vals.size then return ← alt args j vals[j]! p k
      let mut rest := vals.back!
      for j' in (List.range (vals.size - 2 - j)).reverse do
        let i := j + 1 + j'
        rest := mkApp5 (mkConst ``tagIte) S t (lit i) vals[i]! rest
      let iff := mkApp2 (mkConst ``eq_iff) t (lit j)
      let cnd := eqE t (lit j)
      split cnd e k
        (fun h k => do
          let h ← mkAppM ``Iff.mpr #[iff, h]
          alt args j vals[j]! (← p.trans (some (mkAppN (mkConst ``tagIte_eq) #[S, t, lit j, vals[j]!, rest, h]))) k)
        (fun h k => do
          let h ← mkAppM ``mt #[← mkAppM ``Iff.mp #[iff], h]
          go (j+1) (← p.trans (some (mkAppN (mkConst ``tagIte_ne) #[S, t, lit j, vals[j]!, rest, h]))) k)
    go 0 none k
  ptrCases (args : Array Expr) (v e : Expr) (alt : Array Expr → Nat → Expr → Pf → Kont → CompileM Out) (k : Kont) : CompileM Out := do
    let ctx ← read
    let X := ctx.X
    let c := v.appArg!
    let bs ← X.boxed.get
    let some i := X.proj.idxOf? v.getAppArgs[2]! | throwError "internal: boxed type"
    let cs := bs[i]!.ctors
    -- constructors without fields first
    let order := (Array.range cs.size).filter (cs[·]!.fields.isEmpty) ++ (Array.range cs.size).filter (!cs[·]!.fields.isEmpty)
    let P (z : Expr) : MetaM Expr := X.ptrVal i z
    let tagOf (z : Expr) := modE z (lit (2^tagBits))
    let rec go (n : Nat) (k : Kont) : CompileM Out := do
      let j := order[n]!
      let C := cs[j]!
      let cnd := if C.fields.isEmpty then eqE c (lit C.tag) else eqE (tagOf c) (lit C.tag)
      let here (h : Expr) (k : Kont) : CompileM Out := do
        if C.fields.isEmpty then
          let h ← mkAppM ``Iff.mpr #[mkApp2 (mkConst ``eq_iff) c (lit C.tag), h]
          let g ← withLocalDeclD `z natE fun z => do mkLambdaFVars #[z] (← P z)
          alt args j C.fn (some (← mkEqTrans (← mkCongrArg g h) (← nullary i C.tag))) k
        else
          needCode
          let p ← reify c
          site heapTable ctx.width (.load p) (cellFactM ctx) fun ys hy => do
            let y0 := ys.head!
            same y0 c fun h0 => do
              -- `y0 % 64 = tag`, from the same for `c`
              let g ← withLocalDeclD `z natE fun z => do mkLambdaFVars #[z] (isOdd (eqE (tagOf z) (lit C.tag)))
              let h ← mkEqMP (← mkCongrArg g (← mkEqSymm h0)) h
              let q ← loaded i C y0 ys hy h
              let g ← withLocalDeclD `z natE fun z => do mkLambdaFVars #[z] (← P z)
              let q ← mkEqTrans (← mkCongrArg g (← mkEqSymm h0)) q
              let n := lengths (← C.fields.mapM fun T => X.nregs T)
              let w := mkAppN C.fn (← X.decodeFields X.ptrVal C.fields (ys.toArray.extract 1 (n+1)))
              alt args j w (some q) k
      if n + 1 = order.size then assertOdd cnd fun h => here h k
      else split cnd e k here fun _ k => go (n+1) k
    go 0 k

/-- decisions of `p` -/
partial def compileDecision (e : Expr) (c : Name) (args : Array Expr) (p : Expr) (k : Kont) : CompileM (Option Out) := do
  let ret (r h : Expr) : CompileM Out := k.run (decE p r h) (some (mkApp4 (mkConst ``decOf_eq) p e r h))
  match c, args.size with
  | ``Decidable.isTrue, 2 => return some (← ret (lit 1) (mkApp2 (mkConst ``iff_of_true') p args[1]!))
  | ``Decidable.isFalse, 2 => return some (← ret (lit 0) (mkApp2 (mkConst ``iff_of_false') p args[1]!))
  | ``decOf, 3 => return some (← k.run e none)
  | ``Decidable.intro, 3 =>
    return some (← compile args[1]! { run := fun v q => do
      let r := (← regsOf boolE v)[0]!
      let v' := bitE r   -- `v` may be `true` or `false`
      let hb ← mkEqTrans (← q.get args[1]!) (← mkExpectedTypeHint (← mkEqRefl v) (← mkEq v v'))
      let h ← mkExpectedTypeHint (← mkEqRefl args[1]!) (← mkEq (mkApp2 (mkConst ``Decidable.decide) p e) args[1]!)
      ret r (mkAppN (mkConst ``iff_of_decide) #[p, e, args[1]!, r, h, hb]) })
  | _, _ =>
    primCond? p ret

/-- `k r h` with `h : p ↔ r % 2 = 1` -/
partial def compileCond (p : Expr) (inst? : Option Expr) (k : Expr → Expr → CompileM Out) : CompileM Out := do
  tick
  let p := p.consumeMData.headBeta
  if let some o ← primCond? p k then return o
  -- the instance decides
  let inst ← match inst? with
    | some i => pure i
    | none => try synthInstance (← mkAppM ``Decidable #[p]) catch _ => throwError "cannot decide{indentExpr p}"
  compile inst { run := fun v _ => do
    unless v.isAppOf ``decOf do throwError "internal: not a decision{indentExpr v}"
    let a := v.getAppArgs
    k a[1]! a[2]! }

/-- conditions with a direct translation -/
partial def primCond? (p : Expr) (k : Expr → Expr → CompileM Out) : CompileM (Option Out) := do
  let X := (← read).X
  let fold (r : Expr) : MetaM Expr := return match ← natVal? r with | some n => lit n | none => r
  let cmp (lem : Name) (mk : Expr → Expr → Expr) (args : Array Expr) (i : Nat) : CompileM Out :=
    compileArgs p.getAppFn args [i, i+1] fun args' q => do
      let (a, b) := (args'[i]!, args'[i+1]!)
      let r ← fold (mk a b)
      k r (iffCongr p (mkAppN p.getAppFn args') r q (mkApp2 (mkConst lem) a b))
  let isNat (T : Expr) : MetaM Bool := return (← whnfD T).isConstOf ``Nat
  -- `a` decides whether `p` is the same as `b` (`l1` or `l2`), or `res`
  let connective (a b : Expr) (both : Name) (mk : Expr → Expr → Expr) (l1 l2 : Name) (onTrue : Bool) (res : Bool) : CompileM Out :=
    compileCond a none fun r h => do
      if (← natVal? r).isNone then
        let res ← tryPure do
          let ref ← IO.mkRef none
          discard <| withReader (fun c => { c with pure := true }) <|
            compileCond b none fun s h' => do ref.set (some (s, h')); return default
          let some x ← ref.get | throwError "internal: no value"
          return x
        if let some (s, h') := res then return ← k (mk r s) (mkAppN (mkConst both) #[a, b, r, s, h, h'])
        -- `k` would be compiled twice
        let ctx ← read
        if ctx.outline && !ctx.pure && ctx.self != some p then
          let e := mkApp (mkConst ``Classical.propDecidable) p
          if let some o ← ownTable? e { run := fun v _ => do let a := v.getAppArgs; k a[1]! a[2]! } then return o
      let side (lem : Name) (pos : Bool) (h1 : Expr) : CompileM Out := do
        let ha := if pos then mkApp4 (mkConst ``Iff.mpr) a (isOdd r) h h1
          else mkApp4 (mkConst ``mt) a (isOdd r) (mkApp3 (mkConst ``Iff.mp) a (isOdd r) h) h1
        let q : Pf := some (mkApp3 (mkConst lem) a b ha)
        if pos == onTrue then compileCond b none fun s h' => k s (iffCongr p b s q h') else
          let s := lit (if res then 1 else 0)
          k s (iffCongr p (mkConst (if res then ``True else ``False)) s q (mkConst (if res then ``true_iff' else ``false_iff')))
      branch r (side l1 true) (side l2 false)
  match_expr p with
  | True => return some (← k (lit 1) (mkConst ``true_iff'))
  | False => return some (← k (lit 0) (mkConst ``false_iff'))
  | Not q => return some (← compileCond q none fun r h => do k (← fold (xorE r (lit 1))) (mkApp3 (mkConst ``not_iff') q r h))
  | And a b => return some (← connective a b ``and_iff' andE ``and_iff_right' ``and_iff_false' true false)
  | Or a b => return some (← connective a b ``or_iff' orE ``or_iff_true' ``or_iff_right' false true)
  | Iff a b => return some (← compileCond a none fun r h => compileCond b none fun s h' => do
      k (← fold (xorE (xorE r s) (lit 1))) (mkAppN (mkConst ``iff_iff') #[a, b, r, s, h, h']))
  | Ne T a b => return some (← compileCond (← mkEq a b) none fun r h => do
      k (← fold (xorE r (lit 1))) (mkAppN (mkConst ``ne_iff') #[T, a, b, r, h]))
  | LE.le T _ _ _ => if ← isNat T then return some (← cmp ``le_iff leE p.getAppArgs 2)
  | LT.lt T _ _ _ => if ← isNat T then return some (← cmp ``lt_iff (fun a b => leE (addE a (lit 1)) b) p.getAppArgs 2)
  | GE.ge T _ _ _ => if ← isNat T then return some (← cmp ``ge_iff (fun a b => leE b a) p.getAppArgs 2)
  | GT.gt T _ _ _ => if ← isNat T then return some (← cmp ``gt_iff (fun a b => leE (addE b (lit 1)) a) p.getAppArgs 2)
  | Nat.le a b => return some (← cmp ``le_iff leE #[a, b] 0)
  | Nat.lt a b => return some (← cmp ``lt_iff (fun a b => leE (addE a (lit 1)) b) #[a, b] 0)
  | Eq T a b =>
    if ← isNat T then return some (← cmp ``eq_iff eqE p.getAppArgs 1)
    if (← whnfD T).isConstOf ``Bool then
      return some (← compileArgs p.getAppFn #[T, a, b] [1, 2] fun args q => do
        let r := (← regsOf boolE args[1]!)[0]!
        let s := (← regsOf boolE args[2]!)[0]!
        let p' := mkAppN p.getAppFn args
        if (← natVal? s) == some 1 then
          return ← k r (iffCongr p p' r q (mkApp (mkConst ``bit_iff) r))
        let r' ← fold (if (← natVal? s) == some 0 then xorE r (lit 1) else xorE (xorE r s) (lit 1))
        k r' (iffCongr p p' r' q (if (← natVal? s) == some 0 then mkApp (mkConst ``bit_iff_false) r else mkApp2 (mkConst ``bit_eq_iff) r s)))
  | _ => pure ()
  if let .forallE _ a b _ := p then
    if !b.hasLooseBVars then
      if ← isProp a then
        return some (← connective a b ``imp_iff' (fun r s => orE (xorE r (lit 1)) s) ``imp_iff_right' ``imp_iff_true' true true)
  if let some q ← quantifier? p then
    let some (_, _, r) := (← inferType q).eq? | throwError "internal: quantifier"
    return some (← compileCond r none fun s h => k s (iffCongr p r s (some q) h))
  -- rules
  let some c := p.getAppFn.constName? | return none
  if ← hasRules c then
    let args := p.getAppArgs
    let is ← (List.range args.size).filterM fun i => do isData (← inferType args[i]!)
    let ok ← is.allM fun i => do try discard <| X.enc (← inferType args[i]!); return true catch _ => return false
    if ok then
      let s ← get
      let found ← IO.mkRef false
      try
        return some (← compileArgs p.getAppFn args is fun args q => do
          let some (r, q') ← applyRule? (mkAppN p.getAppFn args) X.default | throwError "no rule applies"
          found.set true
          let q ← q.trans (some q')
          compileCond r none fun s h => k s (iffCongr p r s q h))
      catch ex =>
        if ← found.get then throw ex
        if let .internal .. := ex then throw ex
        set s
  return none

/-- a call of a recursive function -/
partial def compileCall (e : Expr) (c : Name) (us : List Level) (args : Array Expr) (k : Kont) : CompileM Out := do
  let X := (← read).X
  let f := mkConst c us
  let data ← (Array.range args.size).filterM fun i => do isData (← inferType args[i]!)
  -- numerals that types depend on stay as they are
  let mut fty ← inferType f
  let mut static : Array Nat := #[]
  let mut tys : Array Expr := #[]
  for a in args do
    fty ← whnf fty
    let .forallE _ d b _ := fty | throwError "partial application:{indentExpr e}"
    tys := tys.push d
    fty := b.instantiate1 a
  let ftyF ← inferType f
  let deps ← forallBoundedTelescope ftyF args.size fun xs res => do
    let mut deps := #[]
    for h : i in [0:xs.size] do
      let mut used := res.containsFVar xs[i].fvarId! && !res.isAppOf ``Decidable
      for y in xs.extract (i+1) xs.size do
        -- without default values, which may mention other arguments
        let t := (← inferType y).cleanupAnnotations
        if t.containsFVar xs[i].fvarId! then unless ← isProp t do used := true
      if used then deps := deps.push i
    return deps
  for i in data do
    if deps.contains i then
      if args[i]!.hasFVar then throwError "the types in this call depend on `{args[i]!}`:{indentExpr e}"
      static := static.push i
  let data := data.filter (!static.contains ·)
  let g ← congrTarget f args
  let args0 := args
  compileArgs g args data.toList fun args p => do
    -- registers
    let rec go (is : List Nat) (args : Array Expr) (p : Pf) (rs : Array (Array Expr)) : CompileM Out := do
      match is with
      | i :: is =>
        let T ← inferType args[i]!
        materialize T args[i]! fun r q => do
          let (args, q) ← congrAt g args i (← X.decode T r) q
          go is args (← p.trans q) (rs.push r)
      | [] => finish data args rs (← k.step f args0 args p)
    go data.toList args p #[]
where
  finish (dataIdx : Array Nat) (args : Array Expr) (rs : Array (Array Expr)) (k : Kont) : CompileM Out := do
    let ctx ← read
    let X := ctx.X
    let f := mkConst c us
    -- arguments that stay in the function
    let mut caps : Array Expr := #[]
    let mut fixed := args
    for i in [0:args.size] do
      unless dataIdx.contains i do
        let a := args[i]!
        unless ← isProof a do
          let a := (← Core.betaReduce (← instantiateMVars a)).eta
          fixed := fixed.set! i a
          for v in (collectFVars {} a).fvarIds do
            let v := mkFVar v
            if v == X.hd || caps.contains v then continue
            unless ctx.env.contains v do throwError "a function argument uses a proof or a local variable:{indentExpr a}"
            caps := caps.push v
    let decls ← dataIdx.mapM fun i => do let T ← inferType args[i]!; return (`x, fun _ => pure T)
    let argTys ← dataIdx.mapM fun i => inferType args[i]!
    let (fn, res, proofs) ← withLocalDeclsD decls fun ys => do
      let mut new := fixed
      for i in dataIdx, y in ys do new := new.set! i y
      let rec build (i : Nat) (new : Array Expr) (hs : Array Expr) : CompileM (Expr × Expr × Array Nat) := do
        if h : i < new.size then
          if (← isProof args[i]!) then
            let fty ← whnf (← inferType (mkAppN f (new.extract 0 i)))
            let .forallE _ d _ _ := fty | throwError "internal: proof argument"
            withLocalDeclD `h d fun h => do
              let (a, b, ps) ← build (i+1) (new.set! i h) (hs.push h)
              return (a, b, #[i] ++ ps)
          else build (i+1) new hs
        else
          let call := mkAppN f new
          return (← mkLambdaFVars (caps ++ ys ++ hs) call, ← inferType call, #[])
      build 0 new #[]
    let isDec := res.isAppOfArity ``Decidable 1
    let nres ← if isDec then pure 1 else X.nregs res
    let regs := caps ++ rs.flatten
    let F : Fun := { fn, caps := caps.size, args := argTys, proofs := proofs.size, res := if isDec then none else some res, nargs := regs.size, nres, loop := false }
    if let some (self, leaf) := k.loop then
      if fn == self then return ← leaf regs none
    -- a call from the loop itself in another place makes it a function with a table
    callTable F regs (mkAppN f args) (proofs.map (args[·]!)) k

end

end Tally
