import Tally.Compile

/-!
# From a goal to a proof (untrusted)

1. Compile the goal, and the recursive functions it calls (`Tally.Compile`).
2. Run the program with compiled code, and record tables of calls, cells, and loop states.
3. Pack the tables, find the hints, and let the kernel check them. Each check is a lemma of its own, so
   that the kernel can release its memory.
-/
namespace Tally
open Lean Meta

register_option tally.maxSteps : Nat := {
  defValue := 10000000
  descr := "maximum number of steps `tally` runs before giving up"
}

register_option tally.chunk : Nat := {
  defValue := 65536
  descr := "number of loop steps that `tally` checks together if the loop multiplies or divides two \
    variables, or looks something up; other loops need less memory, and four times as many steps are checked together"
}

/-! ## Programs as expressions -/

def Code.remap {α : Type} (r : Nat → Nat → Nat) : Code α → Code α
  | .leaf es => .leaf es
  | .out g => .out g
  | .letE e a => .letE e (a.remap r)
  | .ite c a b => .ite c (a.remap r) (b.remap r)
  | .gate i a => .gate i (a.remap r)
  | .same x y a => .same x y (a.remap r)
  | .assert c a => .assert c (a.remap r)
  | .site t len i a => .site (r t i) len i (a.remap r)

def Code.toExpr (α : Expr) : Code OutInfo → Expr
  | .leaf es => mkApp2 (mkConst ``Code.leaf) α (Lean.toExpr es)
  | .out g => mkApp2 (mkConst ``Code.out) α (g []).g
  | .letE e a => mkApp3 (mkConst ``Code.letE) α (Lean.toExpr e) (a.toExpr α)
  | .ite c a b => mkApp4 (mkConst ``Code.ite) α (Lean.toExpr c) (a.toExpr α) (b.toExpr α)
  | .gate i a => mkApp3 (mkConst ``Code.gate) α (lit i) (a.toExpr α)
  | .same x y a => mkApp4 (mkConst ``Code.same) α (Lean.toExpr x) (Lean.toExpr y) (a.toExpr α)
  | .assert c a => mkApp3 (mkConst ``Code.assert) α (Lean.toExpr c) (a.toExpr α)
  | .site t len i a => mkApp5 (mkConst ``Code.site) α (lit t) (lit len) (lit i) (a.toExpr α)

/-- whether finding the hints needs the values of all registers -/
partial def Exp.dynamic (H : Array Hint) : Exp → Bool
  | .reg _ | .const _ => false
  | .add a b | .sub a b | .land a b | .lor a b | .xor a b | .le a b | .eq a b => a.dynamic H || b.dynamic H
  | .divPow a _ | .modPow a _ => a.dynamic H
  | .sel c a b => c.dynamic H || a.dynamic H || b.dynamic H
  | .mul a b i => (match H[i]? with | some (.mul ..) => false | _ => true) || a.dynamic H || b.dynamic H
  | .div .. | .mod .. => true

def Code.dynamic {α : Type} (H : Array Hint) : Code α → Bool
  | .out _ => false
  | .leaf es => es.any (·.dynamic H)
  | .letE e a | .assert e a => e.dynamic H || a.dynamic H
  | .same x y a => x.dynamic H || y.dynamic H || a.dynamic H
  | .ite c a b => c.dynamic H || a.dynamic H || b.dynamic H
  | .gate _ a => a.dynamic H
  | .site .. => true

/-! ## Compiling functions -/

structure Compiled where
  code : Code OutInfo
  sites : Std.HashMap Nat Site
  hints : Array Hint
  /-- `fun hd hN => …`, a proof of the code's `vc` -/
  pf : Expr

instance : Inhabited Compiled := ⟨⟨.leaf [], {}, #[], default⟩⟩

def envE : Expr := mkApp (mkConst ``List [0]) natE
def getReg (s : Expr) (i : Nat) : Expr := mkApp4 (mkConst ``List.getD [0]) natE s (lit i) (lit 0)

/-- `fun s => e`, where `s` holds the registers -/
def abstractEnv (e : Expr) : CompileM Expr := do
  let env := (← read).env.toArray
  withLocalDeclD `s envE fun s => do
    mkLambdaFVars #[s] (e.replaceFVars env ((Array.range env.size).map (getReg s)))

/-- the call of `f` for these registers, without its proofs -/
def Fun.call (f : Fun) (X : Types) (args : Array Expr) : MetaM Expr := do
  let mut rs := args.extract f.caps args.size
  let mut vs := args.extract 0 f.caps
  for T in f.args do
    let n ← X.nregs T
    vs := vs.push (← X.decode T (rs.extract 0 n))
    rs := rs.extract n rs.size
  return f.fn.beta vs

def isolated (x : CompileM Out) : CompileM Compiled := do
  modify fun s => { s with sites := {}, hints := #[] }
  let o ← x
  let s ← get
  let ctx ← read
  return { code := o.code, sites := s.sites, hints := s.hints, pf := ← mkLambdaFVars #[ctx.X.hd, ctx.hN] (settle o.pf) }

def regDecls (n : Nat) (name : Name) : Array (Name × (Array Expr → CompileM Expr)) :=
  (Array.range n).map fun i => (name.appendIndexAfter i, fun _ => pure natE)

def compileLoop (f : Fun) : CompileM Compiled := do
  let X := (← read).X
  let some α := f.res | throwError "internal: loop"
  isolated <| withLocalDeclsD (regDecls f.nargs `a) fun as => withLocalDeclD `x α fun x => do
    let call ← f.call X as
    let some (body, p0) ← codeEqn? call | throwError "no code equation for{indentExpr call}"
    let out (v : Expr) (regs : Option (List Exp)) (p : Pf) : CompileM Out := do
      let g ← abstractEnv v
      let pf ← withLocalDeclD `h (← mkEq v x) fun h => do mkLambdaFVars #[h] (← mkEqTrans (← p.get v) h)
      endWith (.out fun _ => { g, regs }) pf
    let k : Kont := {
      final := true
      run := fun v p => materialize α v fun rs q => do
        named rs (X.decode α) (← p.trans q) fun rs p => do out (← X.decode α rs) (some (← rs.toList.mapM reify)) p
      loop := some (f.fn, fun rs p => named rs (f.call X) p fun rs p => do
        let es ← rs.toList.mapM reify
        let c ← f.call X rs
        let pf ← withLocalDeclD `h (← mkEq c x) fun h => do mkLambdaFVars #[h] (← mkEqTrans (← p.get c) h)
        endWith (.leaf es) pf)
      raw := f.fn.getLambdaBody.getAppFn.constName?.map fun c => (c, fun e p => out e none p) }
    let o ← withReader (fun c => { c with env := as.toList, main := false }) <| compile body (k.map (some p0))
    o.bind (as.push x) o.code

def compileTable (f : Fun) : CompileM Compiled := do
  let X := (← read).X
  let n := 1 + f.nargs + f.nres
  isolated <| withLocalDeclsD (regDecls n `r) fun rs => do
    let as := rs.extract 1 (1 + f.nargs)
    let out := rs.extract (1 + f.nargs) n
    let o ← lambdaBoundedTelescope (← f.call X as) f.proofs fun hs call => do
      let some (body, p0) ← if f.inline then pure (some (call, ← mkEqRefl call)) else codeEqn? call
        | throwError "no code equation for{indentExpr call}"
      let leaf (es : Array Expr) (D : Expr) (p : Expr) : CompileM Out := do
        -- `p : … = D [es]`, and the leaf states that `[es] = [out]`
        let code := .leaf (← es.toList.mapM reify)
        let (l, r) := (natList es.toList, natList out.toList)
        let pf ← withLocalDeclD `h (← mkEq l r) fun h => do
          mkLambdaFVars (#[h] ++ hs) (← mkEqTrans p (← mkCongrArg D h))
        endWith code pf
      let k : Kont := {
        final := true
        run := fun v p => do
          match f.res with
          | some T => materialize T v fun es q => do
            named es (X.decode T) (← p.trans q) fun es p => do leaf es (← decodeList T es.size) (← p.get call)
          | none =>
            let a := v.getAppArgs
            let P := (← whnfR (← inferType call)).appArg!
            let D ← withLocalDeclD `l envE fun l => mkLambdaFVars #[l] (bitE (getReg l 0))
            named #[a[1]!] (fun rs => return bitE rs[0]!) (some (mkApp4 (mkConst ``decide_bit) P call a[1]! a[2]!)) fun rs p => do
              leaf rs D (← p.get call) }
      let self ← if f.inline then decisionOf? call else pure none
      withReader (fun c => { c with env := rs.toList, main := false, self }) <| compile body (k.map (some p0))
    o.bind rs o.code

/-- For a goal `a = b`: the type, if its values take several registers or cells. -/
def compound? (X : Types) (P : Expr) : MetaM (Option Expr) := do
  let some (T, _, _) := P.eq? | return none
  match ← try some <$> X.enc T catch _ => pure none with
  | some (.struct ..) | some (.sum ..) | some (.ptr _) => return T
  | _ => return none

/-- Code for the goal `P`; it ends with `()` if `P` holds. With `direct`, an equation between lists, pairs etc. is
checked by comparing registers, which can fail for equal values, see `Types.ambiguous`. -/
def compileMain (P : Expr) (direct : Bool) : CompileM Compiled := isolated do
  withReader (fun c => { c with env := [], main := true }) do
    let X := (← read).X
    let done (pf : Expr) : CompileM Out := do
      let u := mkConst ``Unit.unit
      let g ← abstractEnv u
      let pf ← withLocalDeclD `h (← mkEq u u) fun h => mkLambdaFVars #[h] pf
      endWith (.out fun _ => { g, regs := some [] }) pf
    if let (true, some (T, a, b)) := (direct, P.eq?) then
      if ← (return (← compound? X P).isSome) <&&> (return !(← X.ambiguous T)) then
        return ← compile a { run := fun v p => materialize T v fun rs p' => do
          compile b { run := fun w q => materialize T w fun rs' q' => do
            sameAll rs rs' fun hs => do
              -- `a = decode rs = decode rs' = b`
              let l ← (← p.trans p').get a
              let r ← (← q.trans q').get b
              let h ← rewriteRegs (X.decode T) rs rs' hs l
              done (← mkEqTrans h (← mkEqSymm r)) } }
    compileCond P none fun r h => assertOdd r fun h1 => do
      done (mkApp4 (mkConst ``Iff.mpr) P (isOdd r) h h1)

/-- Code that computes `e`. This is only for running it, so there is no proof. -/
def compileValue (e : Expr) : CompileM Compiled := isolated do
  withReader (fun c => { c with env := [], main := true }) do
    let X := (← read).X
    let T ← inferType e
    let nop := mkConst ``True
    compile e { run := fun v _ => materialize T v fun rs _ => do
      let es ← rs.toList.mapM reify
      X.check
      endWith (.out fun _ => { g := nop, regs := some es }) nop }

structure Program where
  ctx : CompileCtx
  funs : Array Fun
  codes : Array Compiled
  main : Compiled

/-- defines a constant for the kernel -/
def mkDef (name : Name) (value : Expr) : MetaM Expr := do
  let value ← instantiateMVars value
  let type ← instantiateMVars (← inferType value)
  let name ← mkAuxDeclName name
  withOptions (Elab.async.set · false) <| addDecl <| .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  return mkConst name

/-- a lemma, so that only the kernel looks at the proof -/
def mkLemma (type proof : Expr) (onError : MessageData) : MetaM Expr := do
  let type ← instantiateMVars type
  let proof ← instantiateMVars proof
  let name ← mkAuxDeclName `_tally
  let t0 ← IO.monoMsNow
  -- synchronously, so that a rejection is reported here
  try
    withOptions (Elab.async.set · false) <| addDecl (.thmDecl { name, levelParams := [], type, value := proof })
    let head := proof.getAppFn.constName?.getD .anonymous
    trace[tally.lemmas] "{(← IO.monoMsNow) - t0} ms: {head}"
  catch ex =>
    trace[tally.lemmas] "{ex.toMessageData}"
    throwError onError
  return mkConst name

/-- Compiles with `main`, and then all functions that come up. -/
partial def withProgram {α : Type} (eqns : Array Expr) (main : CompileM Compiled) (k : Program → MetaM α) : MetaM α := do
  attempt (← IO.mkRef #[]) (← getEnv) false
where
  attempt (boxed : IO.Ref (Array Boxed)) (env : Environment) (outline : Bool) : MetaM α := do
    let bs ← boxed.get
    let Ts := (bs.map (·.type)).toList
    let D := tupleType Ts
    let r : Except Bool α ← withLocalDeclD `hd (← mkArrow natE D) fun hd => do
      let X : Types := { boxed, known := bs.size, cache := ← IO.mkRef {}, D, hd, proj := tupleProjs Ts }
      try
        let (cell, d0) ← X.mkCell
        let (cell, d0) ← if bs.isEmpty then pure (cell, d0) else do pure (← mkDef `_tally.cell cell, ← mkDef `_tally.default d0)
        let width ← X.cellWidth
        let hNty ← nullaryType D hd cell d0
        withLocalDeclD `hN hNty fun hN => do
          let ctx : CompileCtx := { X, eqns, hN, cell, d0, width, outline }
          let (p, _) ← (all ctx).run ctx |>.run { notGround := ← IO.mkRef {} }
          return .ok (← k p)
      catch ex => match ex with
        | .internal id _ =>
          if id == restartId then return .error outline else if id == outlineId then return .error true else throwError "internal error"
        | _ => throw ex
    match r with
    | .ok r => return r
    | .error outline =>
      setEnv env
      attempt boxed env outline
  all (ctx : CompileCtx) : CompileM Program := do
    let m ← main
    let mut codes := #[]
    let mut i := 0
    while i < (← get).funs.size do
      let f := (← get).funs[i]!
      trace[tally.rules] "after {(← get).steps} steps: {f.fn}"
      let mut c := default
      if f.data.isSome then pure ()
      else if f.loop then
        c ← compileLoop f
        unless c.code.hasLeaf do
          -- not a loop
          if f.res.isSome && (← (try some <$> ctx.X.enc f.res.get! catch _ => pure none)).isSome then
            modify fun s => { s with funs := s.funs.set! i { f with loop := false } }
            c ← compileTable f
      else c ← compileTable f
      codes := codes.push c
      i := i + 1
    return { ctx, funs := (← get).funs, codes, main := m }

  nullaryType (D hd cell d0 : Expr) : MetaM Expr :=
    withLocalDeclD `t natE fun t => do
      let h ← mkAppM ``LE.le #[addE t (lit 1), lit (2^tagBits)]
      let hd' ← mkAppOptM ``cut #[D, d0, hd, t]
      mkForallFVars #[t] (← mkArrow h (← mkEq (mkApp hd t) (cell.beta #[hd', t, natList [t]])))

/-! ## Running the goal -/

structure LoopRun where
  fn : Nat
  trace : Trace
  /-- time, arguments, results -/
  row : List Nat

structure MainRun where
  M : Machine
  env : Env
  /-- the lookups in order: the function or the heap, and the row -/
  js : List (Option Nat × Nat)
  loops : Array LoopRun
  /-- position of the hint of a lookup ↦ position in `loops` -/
  loopOf : Std.HashMap Nat Nat
  /-- whether all checks succeed -/
  ok : Bool
  /-- the registers of the result, if there is one -/
  out : List Nat := []

/-- the registers of a closed value that the kernel computes -/
def evalRaw (e : Expr) : MetaM (List Nat) := do
  let v ← ofExceptKernelException (Kernel.whnf (← getEnv) {} e)
  match v with
  | .lit (.natVal n) => return [n]
  | .const ``true _ => return [1]
  | .const ``false _ => return [0]
  | .const ``Nat.zero _ => return [0]
  | _ => throwError "the kernel cannot evaluate{indentExpr e}"

partial def runMain (P : Program) (max : Nat) : MetaM MainRun := do
  let fns := P.codes.map fun c => { code := c.code, sites := c.sites, hints := c.hints.size : Fn }
  let rows := (P.funs.zip P.codes).map fun (f, c) =>
    { cols := Array.replicate (1 + f.nargs + f.nres) #[], sites := if c.sites.isEmpty then #[] else Array.replicate c.hints.size #[] : Rows }
  let rec go (code : Code OutInfo) (R : MainRun) : MetaM MainRun := do
    match code with
    | .letE e a => go a { R with env := e.eval R.env :: R.env }
    | .ite c a b => go (if c.eval R.env % 2 = 1 then a else b) R
    | .gate _ a => go a R
    | .same x y a => if x.eval R.env = y.eval R.env then go a R else return { R with ok := false }
    | .assert c a => if c.eval R.env % 2 = 1 then go a R else return { R with ok := false }
    | .leaf _ => return { R with js := R.js.reverse }
    | .out g => return { R with js := R.js.reverse, out := ((g []).regs.getD []).map (·.eval R.env) }
    | .site t len i a =>
      if let some (.call fn es) := P.main.sites[i]? then
        if P.funs[fn]!.loop then
          let args := es.map (·.eval R.env)
          -- the same call again?
          if let some (L, j) := R.loops.zipIdx.find? fun (L, _) => L.fn == fn && L.row.extract 1 (1 + args.length) == args then
            return ← go a { R with env := L.row ++ R.env, js := (none, 0) :: R.js, loopOf := R.loopOf.insert i j }
          let (T, M) ← ofExcept (runLoop fns max R.M fns[fn]! args)
          let res ← match T.out.regs with
            | some es => pure (es.map (·.eval T.env))
            | none => evalRaw (mkApp T.out.g (natList (T.env.map lit)))
          let row := 1 :: args ++ res
          return ← go a { R with M, env := row ++ R.env, js := (none, 0) :: R.js, loopOf := R.loopOf.insert i R.loops.size, loops := R.loops.push { fn, trace := T, row } }
      match ← ofExcept (run fns P.main.sites max R.M R.env (.site t len i (.out fun _ => default))) with
      | (.out _ env, used, M) => go a { R with M, env, js := (used.map fun (_, j) => (some t, j)) ++ R.js }
      | _ => throwError "internal: lookup"
  -- the literals come first
  let mut M : Machine := { heap := {}, rows, time := 1 }
  for f in P.funs, i in [0:P.funs.size] do
    if let some g := f.data then
      let (rs, heap) := M.heap.addAll g
      M := { M with heap, rows := M.rows.modify i (·.push (1 :: rs.toList) []), memo := M.memo.insert (i, []) 0 }
  go P.main.code { M, env := [], js := [], loops := #[], loopOf := {}, ok := true }

/-! ## Layout -/

/-- the columns that a lookup returns -/
def gather (cols : Array (Array Nat)) (src : Array Nat) : Array (Array Nat) :=
  cols.map fun c => src.map fun j => if j = 0 then 0 else c.getD (j-1) 0

/-- the part of a table that a check uses -/
structure View where
  cols : Array (Array Nat)
  /-- from positions in the table to positions here; both are counted from 1, and 0 stands for no row -/
  loc : Nat → Nat := id
  /-- the rows, in increasing order; `none` for all -/
  rows : Option (Array Nat) := none

instance : Inhabited View := ⟨{ cols := #[] }⟩

def pick (cols : Array (Array Nat)) (rows : Array Nat) : Array (Array Nat) := cols.map fun c => rows.map (c.getD · 0)

/-- positions of `rows` after the first `n` rows of another table -/
def positions (rows : Array Nat) (n : Nat := 0) : Std.HashMap Nat Nat :=
  rows.foldl (init := (Std.HashMap.emptyWithCapacity rows.size, n + 1)) (fun (m, i) r => (m.insert r i, i + 1)) |>.1

/-- the distinct rows in `uses` (counted from 1 there, from 0 in the result) before row `bound` -/
def distinct (uses : Array (Array Nat)) (bound : Nat) : Array Nat := Id.run do
  let all := uses.foldl (init := #[]) fun out u => u.foldl (init := out) fun out r => if r = 0 || r > bound then out else out.push r
  let mut out := #[]
  for r in all.qsort (· < ·) do
    if out.back? != some (r-1) then out := out.push (r-1)
  return out

/-- the rows in `uses`, or everything if that is not much more than `n` rows -/
def viewOf (cols : Array (Array Nat)) (uses : Array (Array Nat)) (n : Nat) (pieces : Nat := 1) : View :=
  if pieces ≤ 1 && (cols.getD 0 #[]).size ≤ max 4096 (2 * n) then { cols } else
  let rows := distinct uses (cols.getD 0 #[]).size
  let m := positions rows
  { cols := pick cols rows, loc := fun r => if r = 0 then 0 else m.getD (r-1) 0, rows := some rows }

/-- Hints for `n` rows. `tab t` is the view of table `t`, and `want i` the rows that lookup `i` uses. -/
def findHints (c : Compiled) (v n : Nat) (cols : Array (Array Nat)) (tab : Nat → View) (want : Nat → Array Nat) :
    Except (Option String) (List Hint) := do
  let mut H := c.hints
  let mut sites : Std.HashMap Nat (Array (Array Nat)) := {}
  for (i, t) in c.code.lookups do
    let T := tab t
    let (h, src) := planNet (v+1) (T.cols.getD 0 #[]).size ((want i).map T.loc)
    H := H.set! i h
    sites := sites.insert i (gather T.cols src)
  let ((), H') ← (c.code.hints cols.toList (Array.replicate n true)).run { v, n, sites } |>.run H
  return H'.toList

/-- widths of values to try -/
def widths : List Nat := [31, 63, 127, 191, 255, 383, 511, 767, 1023, 2047, 4095, 8191, 16383, 32767]

/-- the first width that `f` accepts, from `lo` on -/
def tryWidths {α : Type} (lo : Nat) (f : Nat → Except (Option String) α) : MetaM (Nat × α) := do
  for v in widths do
    if v ≥ lo then
      match f v with
      | .ok r => return (v, r)
      | .error (some e) => throwError e
      | .error none => pure ()
  throwError "a register has more than {widths.getLast!} bits"

def maxCols (cols : Array (Array Nat)) : Nat := cols.foldl (fun m c => max m (maxOf c)) 0

end Tally

namespace Tally
open Lean Meta

/-! ## The proof -/

def mkNatSucc (n : Expr) : Expr := match n with | .lit (.natVal n) => lit (n+1) | _ => mkApp (mkConst ``Nat.succ) n
def trueE : Expr := mkConst ``true
def reflTrue : Expr := mkApp2 (mkConst ``Eq.refl [1]) boolE trueE
def listE (T : Expr) (xs : List Expr) : Expr :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) T x r) (mkApp (mkConst ``List.nil [0]) T)
def lits (xs : List Nat) : Expr := natList (xs.map lit)
def tablesE (ts : List (List Nat)) : Expr := listE envE (ts.map lits)
def packAll (v n : Nat) (cols : Array (Array Nat)) : List Nat := (cols.map (packColumn (v+1) · 0 n)).toList

/-- the constants that all parts of the proof share -/
structure Consts where
  /-- the decoder of the heap, and the fact about values without cells -/
  hd : Expr
  hN : Expr
  /-- `fun hd table row => …`, the meaning of the tables -/
  phi : Expr
  /-- replaces the variables `hd` and `hN` by the constants -/
  close : Expr → Expr

/-- the meaning of the tables: functions, heap, loops -/
def mkPhi (P : Program) (tabs loops : Array Nat) : MetaM Expr := do
  let X := P.ctx.X
  withLocalDeclD `k natE fun k => withLocalDeclD `r envE fun r => do
    let fact (f : Fun) : MetaM Expr :=
      funFact X f ((Array.range f.nargs).map fun i => getReg r (i+1)) ((Array.range f.nres).map fun i => getReg r (i+1+f.nargs))
    let c := getReg r 0
    let heap ← if (← X.boxed.get).isEmpty then pure (mkConst ``True) else
      mkEq (mkApp X.hd c) (P.ctx.cell.beta #[X.hd, modE c (lit (2^tagBits)), r])
    let ps := (← tabs.mapM fun i => fact P.funs[i]!) ++ #[heap] ++ (← loops.mapM fun i => fact P.funs[i]!)
    let mut e := mkConst ``True
    let mut i := ps.size
    for p in ps.reverse do
      i := i - 1
      e := mkApp4 (mkConst ``cond [1]) (mkSort .zero) (mkApp2 (mkConst ``Nat.beq) k (lit i)) p e
    mkLambdaFVars #[X.hd, k, r] e

def fn1 (n : Name) (T b : Expr) : Expr := .lam n T b .default

/-- the lemma that a function's code is right, for any heap -/
def tableLemma (P : Program) (phi code : Expr) (pos : Nat) (f : Fun) (c : Compiled) : MetaM Expr := do
  let X := P.ctx.X
  let type ← withLocalDeclD `r envE fun r => do
    let phi := mkApp phi X.hd
    let K ← withLocalDeclD `es envE fun es => do
      mkLambdaFVars #[es] (← mkEq es (mkApp3 (mkConst ``List.drop [0]) natE (lit (1 + f.nargs)) r))
    let u := mkConst ``Unit
    let vc := mkAppN (mkConst ``Code.vc) #[u, phi, K, fn1 `x u (mkConst ``True), mkApp2 phi (lit pos) r, code, r]
    return mkApp2 (mkConst ``allN) (lit (1 + f.nargs + f.nres)) (← mkLambdaFVars #[r] vc)
  mkLemma (← mkForallFVars #[X.hd, P.ctx.hN] type) c.pf m!"internal: the kernel rejected the code of{indentExpr f.fn}"

/-- `F`, a loop as a function of its registers -/
def loopFun (X : Types) (f : Fun) : MetaM Expr :=
  withLocalDeclD `s envE fun s => do mkLambdaFVars #[s] (← f.call X ((Array.range f.nargs).map (getReg s)))

def loopLemma (P : Program) (phi code : Expr) (f : Fun) (c : Compiled) : MetaM Expr := do
  let X := P.ctx.X
  let α := f.res.get!
  let F ← loopFun X f
  let type ← withLocalDeclD `s envE fun s => withLocalDeclD `x α fun x => do
    let K ← withLocalDeclD `s' envE fun s' => do mkLambdaFVars #[s'] (← mkEq (mkApp F s') x)
    let Q ← withLocalDeclD `y α fun y => do mkLambdaFVars #[y] (← mkEq y x)
    let vc := mkAppN (mkConst ``Code.vc) #[α, mkApp phi X.hd, K, Q, ← mkEq (mkApp F s) x, mkApp code X.hd, s]
    return mkApp2 (mkConst ``allN) (lit f.nargs) (← mkLambdaFVars #[s] (← mkForallFVars #[x] vc))
  mkLemma (← mkForallFVars #[X.hd, P.ctx.hN] type) c.pf m!"internal: the kernel rejected the code of{indentExpr f.fn}"

/-- Code that checks the cells: every constructor's pointers are smaller than the cell's own code. With a proof
that such cells decode to themselves. -/
def heapCode (P : Program) (phi : Expr) (pos : Nat) : CompileM (Expr × Expr) := do
  let ctx := P.ctx
  let X := ctx.X
  let w := ctx.width
  let c ← isolated <| withLocalDeclsD (regDecls w `y) fun ys => withReader (fun c => { c with env := ys.toList }) do
    let y0 := ys[0]!
    let row := natList ys.toList
    let t := modE y0 (lit (2^tagBits))
    let cut ← mkAppOptM ``cut #[X.D, ctx.d0, X.hd, y0]
    let H ← mkEq (mkApp X.hd y0) (ctx.cell.beta #[cut, t, row])
    let mut cs := #[]
    for b in ← X.boxed.get, i in [0:X.known] do
      for c in b.ctors do unless c.fields.isEmpty do cs := cs.push (i, c)
    let leaf (i : Nat) (c : Ctor) (h : Expr) : CompileM Out := do
      -- `h : t = tag` as a condition
      let h := mkApp4 (mkConst ``Iff.mpr) (eqNat t (lit c.tag)) (isOdd (eqE t (lit c.tag))) (mkApp2 (mkConst ``eq_iff) t (lit c.tag)) h
      let kinds := (← c.fields.mapM fun T => X.kinds T).flatten
      let ptrs := (Array.range kinds.size).filter (kinds[·]!)
      let bs ← X.boxed.get
      let Ts := (bs.map (·.type)).toList
      let ds ← Ts.mapM fun T => X.default T
      let rec go (js : List Nat) (hs : Array Expr) : CompileM Out := do
        match js with
        | j :: js => assertOdd (leE (addE ys[j+1]! (lit 1)) y0) fun h => go js (hs.push h)
        | [] =>
          -- the cell as a function of the values of its pointers
          let val (zs : Array Expr) : MetaM Expr := do
            let ptr (k : Nat) (r : Expr) : MetaM Expr := do
              let some j := ptrs.findIdx? (ys[·+1]! == r) | throwError "internal: pointer"
              return (X.proj[k]!).beta #[zs[j]!]
            let v := mkAppN c.fn (← X.decodeFieldsWith ptr c.fields (ys.extract 1 (kinds.size+1)))
            return tuple Ts (ds.set i v)
          let g1 ← withLocalDeclD `t natE fun t => mkLambdaFVars #[t] (ctx.cell.beta #[cut, t, row])
          let g2 ← withLocalDeclD `t natE fun t => mkLambdaFVars #[t] (ctx.cell.beta #[X.hd, t, row])
          let cuts := ptrs.map fun j => mkApp cut ys[j+1]!
          let pf ← withLocalDeclD `K (mkConst ``True) fun K => withLocalDeclD `H H fun H => do
            let p1 ← mkEqTrans H (← mkCongrArg g1 h)
            let mut p2 ← mkExpectedTypeHint p1 (← mkEq (mkApp X.hd y0) (← val cuts))
            let mut cur := cuts
            for k in [0:ptrs.size] do
              let y := ys[ptrs[k]! + 1]!
              let e := mkAppN (mkConst ``cut_eq) #[X.D, ctx.d0, X.hd, y0, y, hs[k]!]
              let g ← withLocalDeclD `z X.D fun z => do mkLambdaFVars #[z] (← val (cur.set! k z))
              p2 ← mkEqTrans p2 (← mkCongrArg g e)
              cur := cur.set! k (mkApp X.hd y)
            let p3 ← mkEqTrans p2 (← mkExpectedTypeHint (← mkEqSymm (← mkCongrArg g2 h)) (← mkEq (← val cur) (ctx.cell.beta #[X.hd, t, row])))
            mkLambdaFVars #[K, H] p3
          endWith (.leaf []) pf
      go ptrs.toList #[]
    let rec cases (cs : List (Nat × Ctor)) : CompileM Out := do
      match cs with
      | [] => throwError "internal: no cells"
      | [(i, c)] => assertOdd (eqE t (lit c.tag)) (leaf i c)
      | (i, c) :: cs => branch (eqE t (lit c.tag)) (leaf i c) fun _ => cases cs
    let o ← cases cs.toList
    o.bind ys o.code
  -- `fun hd hN ys … => …`, but nothing here needs `hN`
  let code ← mkDef `_tally.code (c.code.toExpr (mkConst ``Unit))
  let F := mkConst ``False
  let type ← withLocalDeclD `r envE fun r => do
    let c0 := getReg r 0
    let cut ← withLocalDeclD `q natE fun q => do
      mkLambdaFVars #[q] (← mkAppM ``ite #[← mkAppM ``LT.lt #[q, c0], mkApp X.hd q, ctx.d0])
    let H ← mkEq (mkApp X.hd c0) (ctx.cell.beta #[cut, modE c0 (lit (2^tagBits)), r])
    let G ← mkArrow H (mkApp3 phi X.hd (lit pos) r)
    let vc := mkAppN (mkConst ``Code.vc) #[mkConst ``Unit, fn1 `k natE (fn1 `r envE F), fn1 `r envE (mkConst ``True),
      fn1 `x (mkConst ``Unit) (mkConst ``True), G, code, r]
    return mkApp2 (mkConst ``allN) (lit w) (← mkLambdaFVars #[r] vc)
  let l ← mkLemma (← mkForallFVars #[X.hd, ctx.hN] type) c.pf "internal: the kernel rejected the heap"
  return (code, l)

end Tally

namespace Tally
open Lean Meta

/-- consecutive rows of a table, with a proof that they are valid -/
structure Piece where
  first : Nat
  size : Nat
  cols : Expr
  proof : Expr

structure Table where
  /-- the number in `Φ` -/
  pos : Nat
  raw : Array (Array Nat)
  pieces : Array Piece := #[]
  deriving Inhabited

/-- what the parts of the proof share -/
structure Shared where
  v : Nat
  /-- the meaning of the tables -/
  Φ : Expr
  tables : Array Table

def Shared.valid (S : Shared) (v pos : Nat) (cols : Expr) : Expr := mkApp3 (mkConst ``Valid) (lit v) (mkApp S.Φ (lit pos)) cols

/-- the rows of a view as a table of their own, with a proof that they are valid -/
def Shared.fetch (S : Shared) (T : Table) (V : View) : MetaM (Expr × Expr) := do
  let φ := mkApp S.Φ (lit T.pos)
  let some rows := V.rows | match T.pieces[0]? with
    | some p => return (p.cols, p.proof)
    | none => return (listE natE [], mkAppN (mkConst ``Valid.empty) #[lit S.v, φ, listE natE [], reflTrue])
  let mut out : Option (Array Nat × Expr × Expr) := none
  for p in T.pieces do
    let here := rows.filter fun r => p.first ≤ r && r < p.first + p.size
    if here.isEmpty then continue
    let (Zs, pf) ← if here.size = p.size then pure (p.cols, p.proof) else do
      let .net lanes net := (planNet (S.v+1) p.size (here.map (· - p.first + 1))).1 | throwError "internal: gather"
      let Zs := lits (packAll S.v here.size (pick T.raw here))
      let pf := mkAppN (mkConst ``Valid.gather) #[lit S.v, φ, p.cols, p.proof, lit lanes, lit here.size, toExpr net, Zs, reflTrue]
      pure (Zs, ← mkLemma (S.valid S.v T.pos Zs) pf "the kernel rejected a selection of rows")
    match out with
    | none => out := some (here, Zs, pf)
    | some (before, Xs, h) =>
      let all := before ++ here
      let cols := lits (packAll S.v all.size (pick T.raw all))
      let pf := mkAppN (mkConst ``Valid.append) #[lit S.v, φ, Xs, Zs, h, pf, lit before.size, reflTrue]
      out := some (all, cols, ← mkLemma (S.valid S.v T.pos cols) pf "the kernel rejected a union of tables")
  match out with
  | some (_, Zs, pf) => return (Zs, pf)
  | none =>
    let Zs := lits (T.raw.map fun _ => 0).toList
    return (Zs, mkAppN (mkConst ``Valid.empty) #[lit S.v, φ, Zs, reflTrue])

/-- `Each (fun k X => Valid v (Φ k) X) first Ts`, from proofs for every table -/
def Shared.each (S : Shared) (v : Nat) (Ts : List (Expr × Expr)) (first : Nat := 0) : Expr × Expr :=
  let pred := .lam `k natE (.lam `X envE (mkApp3 (mkConst ``Valid) (lit v) (mkApp S.Φ (mkBVar 1)) (mkBVar 0)) .default) .default
  let rec go (k : Nat) (Ts : List (Expr × Expr)) : Expr × Expr :=
    match Ts with
    | [] => (listE envE [], mkApp3 (mkConst ``Each.nil) envE pred (lit k))
    | (T, h) :: Ts =>
      let (l, t) := go (k+1) Ts
      (mkApp3 (mkConst ``List.cons [0]) envE T l, mkAppN (mkConst ``Each.cons) #[envE, pred, lit k, T, l, h, t])
  go first Ts

/-- the same tables for `trace_sound` and `goal_sound` -/
def Shared.all (S : Shared) (v : Nat) (Ts : List (Expr × Expr)) : Expr × Expr :=
  let (l, h) := S.each v Ts
  (l, mkApp4 (mkConst ``Each.tables) (lit v) S.Φ l h)

/-- a part of the function tables: the rows that finished in some interval of time -/
structure Chunk where
  /-- for every function: first row, and number of rows -/
  own : Array (Nat × Nat)
  /-- for every function: the rows here, followed by earlier rows that they use -/
  views : Array View
  heap : View

/-- the number of rows that finished before `time` -/
partial def before (times : Array Nat) (time : Nat) : Nat := go 0 times.size where
  go (lo hi : Nat) : Nat :=
    if lo ≥ hi then lo else let m := (lo + hi) / 2; if times[m]! < time then go (m+1) hi else go lo m

/-- The proof of `P`, or `none` if the program finds that `P` is false. -/
def assemble (P : Program) (goal : Expr) : MetaM (Option Expr) := do
  let opts ← getOptions
  let X := P.ctx.X
  let R ← runMain P (tally.maxSteps.get opts)
  unless R.ok do return none
  let rowsOf (i : Nat) := R.M.rows[i]!
  -- positions of the tables: functions, heap, literals, loops
  let tabs := (Array.range P.funs.size).filter fun i => !P.funs[i]!.loop && P.funs[i]!.data.isNone
  let datas := (Array.range P.funs.size).filter fun i => P.funs[i]!.data.isSome
  let heapPos := tabs.size
  let loopPos := heapPos + 1 + datas.size
  let pos (t : Nat) : Nat := if t = heapTable then heapPos else match datas.idxOf? t with
    | some i => heapPos + 1 + i
    | none => (tabs.idxOf? t).getD 0
  let heapCols := (Array.range P.ctx.width).map fun i => R.M.heap.cells.map (·.getD i 0)
  let cells := R.M.heap.cells.size
  let steps := R.loops.foldl (· + ·.trace.steps) 0
  let calls := tabs.foldl (fun n i => n + (rowsOf i).size) 0
  -- also if a loop only mentions them in a branch that is not taken
  let useTables := cells > 0 || calls > 0 || R.loops.any fun L => !P.codes[L.fn]!.code.lookups.isEmpty
  -- lookups of loops that did not run need a position, too
  let mut loopFns := R.loops.map (·.fn)
  let mut loopOf := R.loopOf
  for (i, s) in P.main.sites do
    if let .call fn _ := s then
      if P.funs[fn]!.loop && !loopOf.contains i then
        loopOf := loopOf.insert i loopFns.size
        loopFns := loopFns.push fn
  let phi ← mkDef `_tally.facts (← mkPhi P tabs (datas ++ loopFns))
  let raw (t : Nat) := if t = heapTable then heapCols else (rowsOf t).cols
  let loopMax (L : LoopRun) := max (maxCols L.trace.cols) (L.row.foldl max 0)
  let least (L : LoopRun) := P.codes[L.fn]!.code.minWidth
  let lo := max (bitLen <| max ((tabs ++ datas).foldl (fun m i => max m (maxCols (rowsOf i).cols)) (maxCols heapCols)) (R.loops.foldl (fun m L => max m (loopMax L)) 0))
    (P.codes.foldl (fun m c => max m c.code.minWidth) 0)
  let chunk := max 1 (tally.chunk.get opts)
  let slice (cols : Array (Array Nat)) (a n : Nat) := cols.map fun c => c.extract a (a+n)
  -- the function tables, by time
  -- memory grows with the number of columns that are looked up
  let cost := tabs.foldl (init := 0) fun n i => n + (rowsOf i).size * (P.codes[i]!.code.lookups.foldl (fun n (_, t) => n + (raw t).size) 1)
  let budget := 80 * chunk
  let nChunks := max 1 ((cost + budget - 1) / budget)
  let chunks : Array Chunk := (Array.range (if useTables then nChunks else 0)).map fun c =>
    let time (c : Nat) := c * ((R.M.time + nChunks) / nChunks) + 1
    let own := tabs.map fun i =>
      let ts := (rowsOf i).cols[0]!
      let a := before ts (time c)
      (a, (if c + 1 = nChunks then ts.size else before ts (time (c+1))) - a)
    -- the rows of table `t` that this part uses
    let uses (t : Nat) : Array (Array Nat) := (tabs.zip own).foldl (init := #[]) fun out (i, a, n) =>
      P.codes[i]!.code.lookups.foldl (init := out) fun out (j, t') =>
        if t' = t then out.push (((rowsOf i).sites.getD j #[]).extract a (a+n)) else out
    let views := (tabs.zip own).map fun (t, a, n) =>
      if a = 0 then { cols := slice (rowsOf t).cols 0 n } else
      let rows := distinct (uses t) a
      let m := positions rows n
      { cols := (slice (rowsOf t).cols a n).zipWith (· ++ ·) (pick (rowsOf t).cols rows), rows := some rows
        loc := fun r => if r > a then r - a else if r = 0 then 0 else m.getD (r-1) 0 }
    -- lookups are as wide as the heap or the rows of one function, whichever is larger
    let n := own.foldl (max · ·.2) 0
    { own, views, heap := viewOf heapCols (uses heapTable) n }
  -- the loops, in parts
  let parts (L : LoopRun) : List (Nat × Nat) :=
    let c := P.codes[L.fn]!
    let chunk := chunk * if c.code.dynamic c.hints then 1 else 4
    (List.range ((L.trace.steps + chunk - 1) / chunk)).map fun j => (j * chunk, min chunk (L.trace.steps - j * chunk))
  let loopWant (L : LoopRun) (a n : Nat) (j : Nat) := (L.trace.sites.getD j #[]).extract a (a+n)
  let loopView (L : LoopRun) (a n : Nat) (t : Nat) : View :=
    if !(t = heapTable || tabs.contains t) then { cols := raw t } else
    let uses := P.codes[L.fn]!.code.lookups.foldl (init := #[]) fun out (j, t') => if t' = t then out.push (loopWant L a n j) else out
    if uses.isEmpty then { cols := raw t, rows := some #[] } else viewOf (raw t) uses n (if t = heapTable then 1 else nChunks)
  let loopHints (L : LoopRun) (v a n : Nat) : Except (Option String) (List Hint) :=
    let views := P.codes[L.fn]!.code.lookups.foldl (init := (∅ : Std.HashMap Nat View)) fun m (_, t) => if m.contains t then m else m.insert t (loopView L a n t)
    findHints P.codes[L.fn]! v n (slice L.trace.cols a n) (fun t => views.getD t default) (loopWant L a n)
  -- the width of the lanes, and the hints
  let (v, blockHints, partHints) ← if !useTables then pure (0, #[], #[]) else tryWidths lo fun v => do
    let hs ← chunks.mapM fun C => (tabs.zip C.own).mapM fun (i, a, n) =>
      findHints P.codes[i]! v n (slice (rowsOf i).cols a n)
        (fun t => if t = heapTable then C.heap else match tabs.idxOf? t with | some k => C.views[k]! | none => { cols := raw t })
        fun j => ((rowsOf i).sites.getD j #[]).extract a (a+n)
    let ls ← R.loops.mapM fun L => do
      if P.codes[L.fn]!.code.dynamic P.codes[L.fn]!.hints then (parts L).toArray.mapM fun (a, n) => loopHints L v a n else return #[]
    return (hs, ls)
  let v := if useTables then v else (widths.find? (· ≥ lo)).getD 0
  -- the heap
  let mk ← withLocalDeclD `rec (← mkArrow natE X.D) fun rec => withLocalDeclD `c natE fun c => withLocalDeclD `r envE fun r => do
    mkLambdaFVars #[rec, c, r] (P.ctx.cell.beta #[rec, modE c (lit (2^tagBits)), r])
  let heapE := lits (packAll v cells heapCols)
  let (hd, hN) ← if (← X.boxed.get).isEmpty then
      let hd := fn1 `c natE (mkConst ``Unit.unit)
      pure (hd, fn1 `t natE (.lam `h (← withLocalDeclD `t natE fun t => return (← mkAppM ``LE.le #[addE t (lit 1), lit (2^tagBits)]).abstract #[t])
        (mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Unit) (mkConst ``Unit.unit)) .default))
    else
      let hd ← mkDef `_tally.heap (mkAppN (mkConst ``heapDec) #[X.D, mk, P.ctx.d0, mkApp3 (mkConst ``cell) (lit v) (lit tagBits) heapE])
      let hNty := (← inferType P.ctx.hN).replaceFVar X.hd hd
      let pf := mkAppN (mkConst ``heap_nullary) #[X.D, P.ctx.cell, P.ctx.d0, lit v, lit tagBits, heapE]
      pure (hd, ← mkLemma hNty pf "internal: the kernel rejected the values without cells")
  let close (e : Expr) : Expr := e.replaceFVars #[X.hd, P.ctx.hN] #[hd, hN]
  let mut S : Shared := { v, Φ := mkApp phi hd, tables := #[] }
  let single (cols pf : Expr) (n : Nat) : Piece := { first := 0, size := n, cols, proof := pf }
  if useTables then
    S := { S with tables := tabs.mapIdx fun k t => { pos := k, raw := raw t } }
    let heapPf ← if cells = 0 then
        pure (mkAppN (mkConst ``Valid.empty) #[lit v, mkApp S.Φ (lit heapPos), heapE, reflTrue])
      else
        let ((code, l), _) ← (heapCode P phi heapPos).run P.ctx |>.run { notGround := ← IO.mkRef {} }
        mkLemma (S.valid v heapPos heapE)
          (mkAppN (mkConst ``heap_sound) #[lit v, X.D, mk, P.ctx.d0, mkApp S.Φ (lit heapPos), lit cells, lit tagBits, heapE, code, mkApp2 l hd hN, reflTrue])
          "the kernel rejected the heap"
    S := { S with tables := S.tables.push { pos := heapPos, raw := heapCols, pieces := #[single heapE heapPf cells] } }
    for i in datas, j in [0:datas.size] do
      let (row, pf) ← literal S P.funs[i]! ((rowsOf i).row 0) (heapPos + 1 + j) cells heapE mk hd close
      S := { S with tables := S.tables.push { pos := heapPos + 1 + j, raw := raw i, pieces := #[single row pf 1] } }
    let blocks ← tabs.mapIdxM fun k i => do
      let code ← mkDef `_tally.code ((P.codes[i]!.code.remap fun t _ => pos t).toExpr (mkConst ``Unit))
      return (code, mkApp2 (← tableLemma P phi code k P.funs[i]! P.codes[i]!) hd hN)
    for C in chunks, H in blockHints do
      unless tabs.isEmpty do
        let pfs ← functionTables S (tabs.map (P.funs[·]!)) blocks C H heapPos
        S := { S with tables := S.tables.mapIdx fun k T => match pfs[k]? with
          | some (cols, pf) => { T with pieces := T.pieces.push { first := C.own[k]!.1, size := C.own[k]!.2, cols, proof := pf } }
          | none => T }
  -- the loops
  let mut loopCode : Std.HashMap Nat (Expr × Expr) := {}
  let mut loopRows : List (Expr × Expr) := []
  for L in R.loops, j in [0:R.loops.size] do
    let f := P.funs[L.fn]!
    let c := P.codes[L.fn]!
    let α := f.res.get!
    if loopCode[L.fn]?.isNone then
      let code ← mkDef `_tally.code (← mkLambdaFVars #[X.hd] ((c.code.remap fun t _ => pos t).toExpr α))
      loopCode := loopCode.insert L.fn (code, ← loopLemma P phi code f c)
    let (code, l) := loopCode[L.fn]!
    let T := mkApp code hd
    let F := close (← loopFun X f)
    let hF := mkApp2 l hd hN
    let call (s : List Nat) : MetaM Expr := return close (← f.call X (s.toArray.map lit))
    let x := close (← X.decode α (L.row.toArray.extract (1 + f.nargs) L.row.length |>.map lit))
    let some := mkApp2 (mkConst ``Option.some [0]) α x
    let vR := if useTables then v else (widths.find? (· ≥ bitLen (loopMax L))).getD 0
    -- the last step
    let uses (t : Nat) := (c.code.lookups.zipIdx.filterMap fun ((j, t'), _) => if t' = t then L.trace.used.lookup j else none).toArray.map (· + 1)
    let views := (S.tables.zip (tabs ++ #[heapTable] ++ datas)).map fun (T, t) => viewOf T.raw #[uses t] 1 T.pieces.size
    let js := L.trace.used.reverse.reverse.map fun (j, r) => match c.code.lookups.lookup j with
      | .some t => (views.getD (pos t) default).loc (r + 1) - 1
      | none => r
    let (tE, hT) := S.all vR (← (S.tables.zip views).toList.mapM fun (T, V) => S.fetch T V)
    let mut pf := mkAppN (mkConst ``result_sound) #[lit vR, α, F, T, S.Φ, lit f.nargs, hF, tE, hT, lits js, lits L.trace.last, x, reflTrue,
      mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) α) some]
    let state (i : Nat) := (L.trace.cols.map (·.getD i 0)).toList
    for ((a, n), p) in (parts L).zipIdx.reverse do
      let (s, s') := (state a, state (a+n))
      let type ← mkEq (← call s) (← call s')
      let tablesFor : MetaM (List (Expr × Expr)) :=
        (S.tables.zip (tabs ++ #[heapTable] ++ datas)).toList.mapM fun (T, t) => S.fetch T (loopView L a n t)
      let check (v : Nat) (H : List Hint) : MetaM Expr := do
        let (tE, hT) := S.all v (← tablesFor)
        let Rs := lits (L.trace.cols.map fun c => packColumn (v+1) (c.extract a (a+n+1)) 0 (n+1)).toList
        mkLemma type (mkAppN (mkConst ``trace_sound) #[lit v, α, F, T, S.Φ, lit f.nargs, hF, tE, hT, toExpr H, Rs, lits s, lits s', lit n, reflTrue, reflTrue])
          "the kernel rejected the trace"
      let low := max (least L) (bitLen (maxCols (slice L.trace.cols a (n+1))))
      let hinted : MetaM Expr := do
        if useTables then
          match partHints[j]?.bind (·[p]?) with
          | .some H => check v H
          | none => match loopHints L v a n with
            | .ok H => check v H
            | .error e => throwError "{e.getD "a value is too large"}"
        else do
          let (v, H) ← tryWidths low fun v => loopHints L v a n
          check v H
      -- without lookups and unknown factors, only an overflow in a branch that is not taken needs new hints
      let part ← if c.code.dynamic c.hints then hinted else
        let v' := if useTables then v else (widths.find? (· ≥ low)).getD 0
        try check v' c.hints.toList catch _ => hinted
      pf := mkAppN (mkConst ``Eq.trans [1]) #[α, ← call s, ← call s', x, part, pf]
    let row := lits L.row
    let vM := if useTables then v else (widths.find? (· ≥ lo)).getD 0
    let k := loopPos + j
    loopRows := loopRows ++ [(row, ← mkLemma (S.valid vM k row) (mkAppN (mkConst ``Valid.single) #[lit vM, mkApp S.Φ (lit k), row, reflTrue, pf])
      "the kernel rejected the result of a loop")]
  -- the goal
  let views := (S.tables.zip (tabs ++ #[heapTable] ++ datas)).map fun (T, t) =>
    viewOf T.raw #[(R.js.filterMap fun (t', j) => if t' == .some t then .some (j+1) else none).toArray] 1 T.pieces.size
  let mut all ← (S.tables.zip views).toList.mapM fun (T, V) => S.fetch T V
  if !loopRows.isEmpty then
    unless useTables do
      -- positions of tables that are not there
      all := (List.range loopPos).map fun k => (listE natE [], mkAppN (mkConst ``Valid.empty) #[lit v, mkApp S.Φ (lit k), listE natE [], reflTrue])
    all := all ++ loopRows
  let js := R.js.map fun (t, j) => match t with
    | .some t => (views.getD (pos t) default).loc (j + 1) - 1
    | none => j
  let (tE, hT) := S.all v all
  let code := (P.main.code.remap fun t i => match loopOf[i]? with | .some j => loopPos + j | none => pos t).toExpr (mkConst ``Unit)
  let u := mkConst ``Unit
  let some := mkApp2 (mkConst ``Option.some [0]) u (mkConst ``Unit.unit)
  let pf := mkAppN (mkConst ``goal_sound) #[lit v, goal, code, S.Φ, close (P.main.pf.beta #[X.hd, P.ctx.hN]), tE, hT, lits js,
    mkApp2 (mkConst ``Eq.refl [1]) (mkApp (mkConst ``Option [0]) u) some]
  let pf ← mkLemma goal pf "the kernel rejected the evaluation of the goal"
  if steps + calls + cells = 0 then trace[tally] "evaluated directly, without a trace" else
    let count (n : Nat) (what : String) := if n = 0 then [] else [s!"{n} {what}{if n = 1 then "" else "s"}"]
    let parts := count steps "loop step" ++ count calls "table row" ++ count cells "heap cell"
    trace[tally] "checked by trace: {", ".intercalate parts}"
  return pf
where
  /-- A literal: the kernel decodes the cells and compares. Returns its table, and a proof that it is valid. -/
  literal (S : Shared) (f : Fun) (row : List Nat) (k cells : Nat) (heapE mk hd : Expr) (close : Expr → Expr) : MetaM (Expr × Expr) := do
    let X := P.ctx.X
    let T := f.res.get!
    let rs := row.toArray.extract 1 row.length |>.map lit
    let fuel := lit ((cells + 1) * 2^tagBits)
    let tableArgs := #[X.D, mk, P.ctx.d0, lit S.v, lit tagBits, heapE, fuel]
    let run := mkAppN (mkConst ``heapRun) tableArgs
    let kinds ← X.kinds T
    let codes := (rs.zip kinds).filterMap fun (r, b) => if b then some r else none
    -- the value as a function of the values of its pointers
    let val (zs : Array Expr) : MetaM Expr :=
      X.decodeWith (fun i c => do
        let some j := codes.idxOf? c | throwError "internal: literal"
        return (X.proj[i]!).beta #[zs[j]!]) T rs
    let mut cur := codes.map fun c => mkApp run c
    let mut pf ← mkLemma (← mkEq f.fn (← val cur)) (mkApp2 (mkConst ``Eq.refl [1]) T f.fn) "the kernel rejected a literal"
    for c in codes, j in [0:codes.size] do
      let h := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkNatSucc c) fuel reflTrue
      let e := mkAppN (mkConst ``heap_literal) (tableArgs ++ #[c, h])
      let g ← withLocalDeclD `z X.D fun z => do mkLambdaFVars #[z] (← val (cur.set! j z))
      let next := cur.set! j (mkApp hd c)
      pf ← mkEqTrans pf (← mkExpectedTypeHint (← mkCongrArg g e) (← mkEq (← val cur) (← val next)))
      cur := next
    let rowE := lits row
    pf ← mkExpectedTypeHint pf (close (← funFact X f #[] rs))
    return (rowE, ← mkLemma (S.valid S.v k rowE) (mkAppN (mkConst ``Valid.single) #[lit S.v, mkApp S.Φ (lit k), rowE, reflTrue, pf]) "internal: literal")

  /-- a part of the function tables, with proofs that they are valid -/
  functionTables (S : Shared) (funs : Array Fun) (blocks : Array (Expr × Expr)) (C : Chunk) (H : Array (List Hint)) (heapPos : Nat) :
      MetaM (Array (Expr × Expr)) := do
    let v := S.v
    let blockT := mkConst ``Block
    let mut bs : List (Expr × Expr × Expr × Expr) := []   -- block, proof of the code, columns, proof of the imported rows
    for k in [0:funs.size] do
      let (a, n) := C.own[k]!
      let T := S.tables[k]!
      let cols := lits (packAll v n (T.raw.map fun c => c.extract a (a+n)))
      let rows := C.views[k]!.rows.getD #[]
      let (imp, hImp) ← if rows.isEmpty then
          let zeros := lits (T.raw.map fun _ => 0).toList
          pure (zeros, mkAppN (mkConst ``Valid.empty) #[lit v, mkApp S.Φ (lit k), zeros, reflTrue])
        else S.fetch T { cols := #[], rows := some rows }
      let b := mkAppN (mkConst ``Block.mk) #[blocks[k]!.1, lit (1 + funs[k]!.nargs), lit n, cols, imp, toExpr H[k]!]
      bs := bs ++ [(b, blocks[k]!.2, cols, hImp)]
    let list := listE blockT (bs.map (·.1))
    -- predicates of `facts_sound`
    let p1 ← withLocalDeclD `k natE fun k => withLocalDeclD `b blockT fun b => withLocalDeclD `r envE fun r => do
      let K ← withLocalDeclD `es envE fun es => do
        mkLambdaFVars #[es] (← mkEq es (mkApp3 (mkConst ``List.drop [0]) natE (mkApp (mkConst ``Block.lead) b) r))
      let u := mkConst ``Unit
      let vc := mkAppN (mkConst ``Code.vc) #[u, S.Φ, K, fn1 `x u (mkConst ``True), mkApp2 S.Φ k r, mkApp (mkConst ``Block.body) b, r]
      let len := mkApp2 (mkConst ``List.length [0]) natE (mkApp (mkConst ``Block.cols) b)
      mkLambdaFVars #[k, b] (mkApp2 (mkConst ``allN) len (← mkLambdaFVars #[r] vc))
    let colPred (fld : Name) : Expr := .lam `k natE (.lam `b blockT (mkApp3 (mkConst ``Valid) (lit v) (mkApp S.Φ (mkBVar 1)) (mkApp (mkConst fld) (mkBVar 0))) .default) .default
    let p3 := colPred ``Block.cols
    let each (p : Expr) (pfs : List Expr) : Expr := Id.run do
      let mut k := bs.length
      let mut l := listE blockT []
      let mut e := mkApp3 (mkConst ``Each.nil) blockT p (lit k)
      for (b, _) in bs.reverse, h in pfs.reverse do
        k := k - 1
        e := mkAppN (mkConst ``Each.cons) #[blockT, p, lit k, b, l, h, e]
        l := mkApp3 (mkConst ``List.cons [0]) blockT b l
      return e
    let hb := each p1 (bs.map (·.2.1))
    let hI := each (colPred ``Block.imp) (bs.map (·.2.2.2))
    let exts ← (S.tables.extract heapPos S.tables.size).toList.mapM fun T => S.fetch T (if T.pos = heapPos then C.heap else { cols := T.raw })
    let (ext, hE) := S.each v exts heapPos
    let mut rest ← mkLemma (mkAppN (mkConst ``Each) #[blockT, p3, lit 0, list])
      (mkAppN (mkConst ``facts_sound) #[lit v, S.Φ, list, ext, hb, hI, hE, reflTrue]) "the kernel rejected the table of calls"
    let mut l := bs.map (·.1)
    let mut out := #[]
    for (b, _, cols, _) in bs, k in [0:bs.length] do
      l := l.tail!
      let args := #[blockT, p3, lit k, b, listE blockT l, rest]
      out := out.push (cols, ← mkLemma (S.valid v k cols) (mkAppN (mkConst ``Each.head) args) "internal: table")
      rest := mkAppN (mkConst ``Each.tail) args
    return out

/-- Proves the closed proposition `P`, or finds that it is false. -/
def proveGoal (P : Expr) (eqns : Array Expr := #[]) : MetaM (Option Expr) :=
  withProgram eqns (compileMain P (direct := true)) fun prog => do
    if let some pf ← assemble prog P then return pf
    let X := prog.ctx.X
    let some T ← compound? X P | return none
    if ← X.ambiguous T <||> (return !(← X.ambiguous T (strict := true))) then return none
    -- the values may be equal nevertheless: ask the `Decidable` instance
    withProgram eqns (compileMain P (direct := false)) fun prog => assemble prog P

/-- the value of the closed term `e`, computed by compiled code -/
def evalValue (e : Expr) (eqns : Array Expr := #[]) : MetaM Expr := withoutModifyingEnv do
  let T ← inferType e
  withProgram eqns (compileValue e) fun P => do
    let R ← runMain P (tally.maxSteps.get (← getOptions))
    let X := P.ctx.X
    -- the cells, from the first to the last; a cell's pointers refer to earlier ones
    let mut done : Array Expr := #[]
    let bs ← X.boxed.get
    for c in R.M.heap.cells do
      done := done.push (← cell X bs done c)
    X.readback (ptr bs done) T R.out.toArray
where
  ptr (bs : Array Boxed) (done : Array Expr) (i c : Nat) : MetaM Expr := do
    if c < 2^tagBits then
      let some C := bs[i]!.ctors.find? (·.tag = c) | throwError "internal: unknown tag"
      return C.fn
    let some v := done[c / 2^tagBits - 1]? | throwError "internal: unknown cell"
    return v
  cell (X : Types) (bs : Array Boxed) (done : Array Expr) (c : Array Nat) : MetaM Expr := do
    for b in bs do
      if let some C := b.ctors.find? (·.tag = c[0]! % 2^tagBits) then
        let mut rs := c.extract 1 c.size
        let mut vs := #[]
        for F in C.fields do
          let n ← X.nregs F
          vs := vs.push (← X.readback (ptr bs done) F (rs.extract 0 n))
          rs := rs.extract n rs.size
        return mkAppN C.fn vs
    throwError "internal: unknown tag"

end Tally
