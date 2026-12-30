import Lean
import Tally.Prim
import Tally.Run
import Tally.Rules

/-!
# How values are held in registers (untrusted)

* `Nat`, `Bool`, machine words, `Char`, `Fin n`: one register; `Int`: two.
* Structures: the registers of their fields. Other types without recursion: a tag, then the fields.
* Recursive types: the code of a cell on the heap.
-/
namespace Tally
open Lean Meta

deriving instance ToExpr for Exp
deriving instance ToExpr for Layer
deriving instance ToExpr for How
deriving instance ToExpr for Hint

initialize registerTraceClass `tally

/-- a proof of an equation, or `none` if the kernel sees that both sides are equal -/
abbrev Pf := Option Expr

def Pf.trans (p q : Pf) : MetaM Pf :=
  match p, q with
  | none, q => return q
  | p, none => return p
  | some p, some q => return some (← mkEqTrans p q)
def Pf.get (p : Pf) (e : Expr) : MetaM Expr := p.getDM (mkEqRefl e)
/-- `congrArg` for `f : (z : T) → R`, where `R` may contain beta redexes with `z` -/
def congrFun1 (T : Expr) (f : Expr → MetaM Expr) (p : Expr) : MetaM Expr := do
  let (g, R) ← withLocalDeclD `z T fun z => do
    let e ← f z
    let R ← Core.betaReduce (← instantiateMVars (← inferType e))
    let R ← if R.containsFVar z.fvarId! then whnfR R else pure R
    if R.containsFVar z.fvarId! then throwError "the type of this term depends on a value that is computed:{indentExpr e}"
    return (← mkLambdaFVars #[z] e, R)
  let some (_, a, b) := (← whnfR (← inferType p)).eq? | throwError "internal: equation expected"
  return mkApp6 (mkConst ``congrArg [← getLevel T, ← getLevel R]) T R a b g p

/-- from `a = b` to `f a = f b` -/
def Pf.congr (p : Pf) (T : Expr) (f : Expr → Expr) : MetaM Pf := p.mapM (congrFun1 T fun z => return f z)

def natE : Expr := mkConst ``Nat
def boolE : Expr := mkConst ``Bool
def lit (n : Nat) : Expr := mkRawNatLit n
def natList (xs : List Expr) : Expr :=
  xs.foldr (fun x r => mkApp3 (mkConst ``List.cons [0]) natE x r) (mkApp (mkConst ``List.nil [0]) natE)
def isNumLit (e : Expr) : Bool :=
  match e with | .lit (.natVal _) => true | _ => e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.isRawNatLit
/-- the value of a closed numeral expression -/
def natLit? (e : Expr) : MetaM (Option Nat) := do
  if let .lit (.natVal n) := e then return some n
  if e.hasFVar || e.hasMVar then return none
  (evalNat e).run

/-- how values of a type are held in registers -/
inductive Enc where
  | nat | bool
  /-- one register `r`, and the value is `ofNat r` -/
  | scalar (ofNat : Expr) (size : Expr)
  | int
  /-- the fields, one after the other -/
  | struct (ctor : Expr) (fields : Array Expr)
  /-- a tag, then fields. For each constructor: its field types and the places of the registers of the fields. -/
  | sum (ctors : Array (Expr × Array Expr × Array Nat)) (kinds : Array Bool)
  /-- the code of a cell of boxed type `i` -/
  | ptr (i : Nat)
  /-- the value is `f r`, where `r : R` is held in the registers -/
  | view (f R : Expr)
  deriving Inhabited

structure Ctor where
  /-- applied to the parameters -/
  fn : Expr
  fields : Array Expr
  tag : Nat
  deriving Inhabited

/-- a recursive type -/
structure Boxed where
  type : Expr
  ctors : Array Ctor
  deriving Inhabited

initialize registerTraceClass `tally.lemmas
initialize registerTraceClass `tally.rules
initialize restartId : InternalExceptionId ← registerInternalExceptionId `tally.restart
initialize impureId : InternalExceptionId ← registerInternalExceptionId `tally.impure
/-- the program is large; try again with more functions -/
initialize outlineId : InternalExceptionId ← registerInternalExceptionId `tally.outline
initialize notTailId : InternalExceptionId ← registerInternalExceptionId `tally.notTail

/-- The types that the program at hand uses. -/
structure Types where
  boxed : IO.Ref (Array Boxed)
  /-- the number of boxed types when compilation started. If there are more now, it has to start again. -/
  known : Nat
  cache : IO.Ref (Std.HashMap Expr Enc)
  /-- product of the boxed types, and `Nat → D`, which decodes the heap -/
  D : Expr
  hd : Expr
  proj : Array Expr

/-- constructors of an inductive type, applied to its parameters, with their field types -/
def ctorsOf (T : Expr) : MetaM (Option (InductiveVal × Array (Expr × Array Expr))) := do
  let .const I us := T.getAppFn | return none
  let some (.inductInfo info) := (← getEnv).find? I | return none
  if info.numIndices != 0 || T.getAppNumArgs != info.numParams || info.isUnsafe then return none
  let ps := T.getAppArgs
  let cs ← info.ctors.toArray.mapM fun c => do
    let fn := mkAppN (mkConst c us) ps
    let mut ty ← instantiateForall (← inferType (mkConst c us)) ps
    let mut fields := #[]
    repeat
      match ← whnf ty with
      | .forallE _ d b _ =>
        if b.hasLooseBVars then throwError "the type `{T}` is not supported: a field of `{c}` depends on another one"
        if ← isProp d then throwError "the type `{T}` is not supported: `{c}` has a field that is a proof"
        fields := fields.push d
        ty := b
      | _ => break
    return (fn, fields)
  return some (info, cs)

mutual

partial def Types.enc (X : Types) (T : Expr) : MetaM Enc := do
  if let some r := (← X.cache.get)[T]? then return r
  let r ← go (← whnfD T)
  X.cache.modify (·.insert T r)
  return r
where go (T : Expr) : MetaM Enc := do
  if T.hasFVar || T.hasMVar then throwError "the type `{T}` is not supported here"
  let scalar (c : Name) (n : Nat) := Enc.scalar (mkConst c) (lit n)
  match_expr T with
  | Nat => return .nat
  | Bool => return .bool
  | UInt8 => return scalar ``UInt8.ofNat (2^8)
  | UInt16 => return scalar ``UInt16.ofNat (2^16)
  | UInt32 => return scalar ``UInt32.ofNat (2^32)
  | UInt64 => return scalar ``UInt64.ofNat (2^64)
  | Char => return scalar ``Char.ofNat 0
  | Int => return .int
  | BitVec w =>
    let some w ← natLit? w | throwError "the type `{T}` is not supported: its width is not a numeral"
    return .scalar (mkApp (mkConst ``BitVec.ofNat) (lit w)) (lit (2^w))
  | Fin n =>
    let some m ← natLit? n | throwError "the type `{T}` is not supported: its bound is not a numeral"
    if m = 0 then throwError "the type `{T}` is empty"
    return .scalar (mkApp2 (mkConst ``Fin.ofNat) n (← synthInstance (← mkAppM ``NeZero #[n]))) (lit m)
  | _ =>
    unless (← getLevel T) == Level.one do throwError "the type `{T}` is not supported"
    if let some (f, R) ← view? T then
      discard <| X.enc R
      return .view f R
    let some (info, cs) ← ctorsOf T | throwError "the type `{T}` is not supported"
    if info.isRec || info.isNested || info.all.length > 1 then
      let bs ← X.boxed.get
      for h : i in [0:bs.size] do
        if ← isDefEq bs[i].type T then return .ptr i
      let used := bs.foldl (fun n b => n + b.ctors.size) 0
      if used + cs.size > 2^tagBits then throwError "too many constructors"
      X.boxed.set (bs.push { type := T, ctors := cs.mapIdx fun i (fn, fields) => { fn, fields, tag := used + i } })
      -- register the types of the fields, too
      for (_, fields) in cs do for f in fields do discard <| X.enc f
      return .ptr bs.size
    else if h : cs.size = 1 then return .struct cs[0].1 cs[0].2
    else if cs.isEmpty then throwError "the type `{T}` is empty"
    else
      -- fields of different constructors share registers of the same kind
      let mut kinds : Array Bool := #[]
      let mut out := #[]
      for (fn, fields) in cs do
        let mut free := Array.range kinds.size
        let mut pos := #[]
        for f in fields do
          for kind in ← X.kinds f do
            match free.find? (kinds[·]! == kind) with
            | some i => pos := pos.push i; free := free.erase i
            | none => pos := pos.push kinds.size; kinds := kinds.push kind
        out := out.push (fn, fields, pos)
      return .sum out kinds

/-- Can different registers stand for the same value of type `T`? This happens for the values of a view, and for
`Int`, where 0 can have either sign. With `strict`, also for types where this is only rare: machine words that were
not reduced, as in `UInt8.ofNat 260`, and `Bool`. -/
partial def Types.ambiguous (X : Types) (T : Expr) (strict := false) : MetaM Bool := do
  let seen ← IO.mkRef (#[] : Array Nat)
  let rec go (T : Expr) : MetaM Bool := do
    match ← X.enc T with
    | .view .. | .int => return true
    | .scalar .. | .bool => return strict
    | .struct _ fields => fields.anyM go
    | .sum ctors _ => ctors.anyM fun (_, fields, _) => fields.anyM go
    | .ptr i =>
      if (← seen.get).contains i then return false
      seen.modify (·.push i)
      let some b := (← X.boxed.get)[i]? | return false
      b.ctors.anyM fun c => c.fields.anyM go
    | _ => return false
  go T

/-- for each register of a value of type `T`, whether it is the code of a cell -/
partial def Types.kinds (X : Types) (T : Expr) : MetaM (Array Bool) := do
  match ← X.enc T with
  | .nat | .bool | .scalar .. => return #[false]
  | .int => return #[false, false]
  | .ptr _ => return #[true]
  | .struct _ fields => return (← fields.mapM X.kinds).flatten
  | .view _ R => X.kinds R
  | .sum _ kinds => return #[false] ++ kinds

end

/-- Lean writes long list literals with `let` -/
partial def inlineLets (e : Expr) : Expr :=
  match e with
  | .mdata _ e => inlineLets e
  | .letE _ _ v b _ => inlineLets (b.instantiate1 v)
  | e => e

/-- the registers of `v : T` if it is a literal. `bad` collects terms that are not. -/
partial def Types.ground (X : Types) (bad : IO.Ref (Std.HashSet Expr)) (T v : Expr) : MetaM (Option (Array GReg)) := do
  if (← bad.get).contains v then return none
  match ← go (inlineLets v) with
  | some r => return some r
  | none => bad.modify (·.insert v); return none
where
  go (v : Expr) : MetaM (Option (Array GReg)) := do
    let enc ← X.enc T
    match enc with
    | .nat => return (← lit? v).map fun n => #[.val n]
    | .bool => return if v.isConstOf ``true then some #[.val 1] else if v.isConstOf ``false then some #[.val 0] else none
    | .scalar f m =>
      let some m ← natLit? m | return none
      let n? ← match_expr v with
        | OfNat.ofNat _ n _ => if f.isConstOf ``Char.ofNat then pure none else return (← lit? n).map fun n => #[.val (n % m)]
        | _ => if v.isApp && v.appFn! == f then lit? v.appArg! else pure none
      return n?.bind fun n => if n < m || (m = 0 && n < 0xd800) then some #[.val n] else none
    | .int =>
      match_expr v with
      | OfNat.ofNat _ n _ => return (← lit? n).map fun n => #[.val 0, .val n]
      | Int.ofNat n => return (← lit? n).map fun n => #[.val 0, .val n]
      | Neg.neg _ _ a => match_expr a with
        | OfNat.ofNat _ n _ => return (← lit? n).map fun n => #[.val 1, .val n]
        | _ => return none
      | _ => return none
    | .struct c fields => ctor v c fields fun rs => rs
    | .view .. => return none
    | .sum ctors kinds =>
      for (c, fields, pos) in ctors, i in [0:ctors.size] do
        if c.getAppFn == v.getAppFn then
          return ← ctor v c fields fun rs => Id.run do
            let mut out := #[.val i] ++ kinds.map fun _ => .val 0
            for p in pos, r in rs do out := out.set! (p+1) r
            return out
      return none
    | .ptr i =>
      for C in (← X.boxed.get)[i]!.ctors do
        if C.fn.getAppFn == v.getAppFn then
          return ← ctor v C.fn C.fields fun rs => #[if rs.isEmpty then .val C.tag else .cell C.tag rs]
      return none
  lit? (n : Expr) : MetaM (Option Nat) := do
    if let .lit (.natVal n) := n then return some n
    match_expr n with
    | OfNat.ofNat _ n _ => if let .lit (.natVal n) := n then return some n else return none
    | _ => natLit? n
  ctor (v c : Expr) (fields : Array Expr) (f : Array GReg → Array GReg) : MetaM (Option (Array GReg)) := do
    unless v.getAppFn == c.getAppFn && v.getAppNumArgs = c.getAppNumArgs + fields.size do return none
    let mut out := #[]
    for T in fields, i in [0:fields.size] do
      let some r ← X.ground bad T (v.getArg! (c.getAppNumArgs + i)) | return none
      out := out ++ r
    return some (f out)

def Types.nregs (X : Types) (T : Expr) : MetaM Nat := return (← X.kinds T).size

/-- checks that no new recursive types came up -/
def Types.check (X : Types) : MetaM Unit := do
  if (← X.boxed.get).size > X.known then throw (.internal restartId)

mutual

/-- The value of type `T` in the registers `rs`. `ptr i c` is the value of the boxed type `i` with code `c`. -/
partial def Types.decodeWith (X : Types) (ptr : Nat → Expr → MetaM Expr) (T : Expr) (rs : Array Expr) : MetaM Expr := do
  match ← X.enc T with
  | .nat => return rs[0]!
  | .bool => return mkApp (mkConst ``bit) rs[0]!
  | .scalar f _ => return mkApp f rs[0]!
  | .int => return mkApp2 (mkConst `Tally.decInt) rs[0]! rs[1]!
  | .ptr i => X.check; ptr i rs[0]!
  | .struct c fields => return mkAppN c (← X.decodeFields ptr fields rs)
  | .view f R => return mkApp f (← X.decodeWith ptr R rs)
  | .sum ctors _ =>
    let d ← withLocalDeclD `l (mkApp (mkConst ``List [0]) natE) fun l => do
      let reg (i : Nat) := mkApp4 (mkConst ``List.getD [0]) natE l (lit i) (lit 0)
      let mut e : Option Expr := none
      let mut i := ctors.size
      for (c, fields, pos) in ctors.reverse do
        i := i - 1
        let v := mkAppN c (← X.decodeFields ptr fields (pos.map fun p => reg (p+1)))
        e := some <| match e with
          | none => v
          | some e => mkApp5 (mkConst ``tagIte) T (reg 0) (lit i) v e
      mkLambdaFVars #[l] e.get!
    return mkApp3 (mkConst ``dec) T d (natList rs.toList)

partial def Types.decodeFields (X : Types) (ptr : Nat → Expr → MetaM Expr) (fields : Array Expr) (rs : Array Expr) : MetaM (Array Expr) := do
  let mut rs := rs
  let mut out := #[]
  for f in fields do
    let n ← X.nregs f
    out := out.push (← X.decodeWith ptr f (rs.extract 0 n))
    rs := rs.extract n rs.size
  return out

end

def Types.decodeFieldsWith := @Types.decodeFields

def Types.ptrVal (X : Types) (i : Nat) (c : Expr) : MetaM Expr := do
  return mkApp5 (mkConst ``ptr) X.D (← X.boxed.get)[i]!.type X.proj[i]! X.hd c

def Types.decode (X : Types) (T : Expr) (rs : Array Expr) : MetaM Expr := X.decodeWith X.ptrVal T rs

/-- some closed value of type `T` -/
partial def Types.default (X : Types) (T : Expr) (seen : List Nat := []) : MetaM Expr := do
  match ← X.enc T with
  | .ptr i =>
    if seen.contains i then throwError "no default value"
    for c in (← X.boxed.get)[i]!.ctors do
      try return mkAppN c.fn (← c.fields.mapM (X.default · (i :: seen))) catch _ => pure ()
    throwError "no default value"
  | .struct c fields => return mkAppN c (← fields.mapM (X.default · seen))
  | .view f R => return mkApp f (← X.default R seen)
  | .sum ctors _ =>
    for (c, fields, _) in ctors do
      try return mkAppN c (← fields.mapM (X.default · seen)) catch _ => pure ()
    throwError "no default value"
  | _ => X.decode T (Array.replicate (← X.nregs T) (lit 0))

/-- the entry at index `i` of a tree of type `Tally.Trie` -/
partial def trieGet (t : Expr) (i : Nat) : Expr :=
  let args := t.getAppArgs
  if args.size = 2 then args[1]! else
  if i = 0 then args[2]! else if i % 2 = 1 then trieGet args[1]! (i/2) else trieGet args[3]! (i/2 - 1)

/-- the string for a list of character literals -/
partial def charLits (l : Expr) (s : String) : Option String :=
  match_expr l with
  | List.cons _ c l => match c.appArg! with
    | .lit (.natVal n) => charLits l (s.push (Char.ofNat n))
    | _ => none
  | _ => some s

/-- The value of type `T` in the registers `rs`, in the form that people write. `ptr i c` is as in `decodeWith`. -/
partial def Types.readback (X : Types) (ptr : Nat → Nat → MetaM Expr) (T : Expr) (rs : Array Nat) : MetaM Expr := do
  let fieldsOf (fields : Array Expr) (rs : Array Nat) : MetaM (Array Expr) := do
    let mut rs := rs
    let mut out := #[]
    for f in fields do
      let n ← X.nregs f
      out := out.push (← X.readback ptr f (rs.extract 0 n))
      rs := rs.extract n rs.size
    return out
  match ← X.enc T with
  | .nat => return mkNatLit rs[0]!
  | .bool => return mkConst (if rs[0]! % 2 = 1 then ``true else ``false)
  | .scalar f m =>
    if f.isConstOf ``Char.ofNat then return mkApp f (lit (Char.ofNat rs[0]!).toNat)
    let n := match m.rawNatLit? with | some m => rs[0]! % m | none => rs[0]!
    if f.isAppOf ``BitVec.ofNat then return mkApp f (mkNatLit n)
    try mkNumeral T n catch _ => return mkApp f (mkNatLit n)
  | .int => return mkIntLit (if rs[0]! % 2 = 1 then -(rs[1]! : Int) else rs[1]!)
  | .ptr i => ptr i rs[0]!
  | .struct c fields => return mkAppN c (← fieldsOf fields rs)
  | .view f R =>
    let r ← X.readback ptr R rs
    if T.isConstOf ``String then return match charLits r "" with | some s => mkStrLit s | none => mkApp f r
    if let (true, some n) := (T.isAppOfArity ``Array 1, r.getAppArgs[1]?.bind (·.nat?)) then
      return ← mkArrayLit T.appArg! ((List.range n).map (trieGet r.getAppArgs[2]!))
    return mkApp f r
  | .sum ctors _ =>
    let some (c, fields, pos) := ctors[rs[0]!]? | throwError "internal: unknown constructor"
    return mkAppN c (← fieldsOf fields (pos.map fun p => rs[p+1]!))

/-! ## The product of the recursive types -/

def tupleType (Ts : List Expr) : Expr :=
  match Ts with
  | [] => mkConst ``Unit
  | [T] => T
  | T :: Ts => mkApp2 (mkConst ``Prod [0, 0]) T (tupleType Ts)
def tuple (Ts vs : List Expr) : Expr :=
  match Ts, vs with
  | _ :: (T' :: Ts'), v :: vs => mkApp4 (mkConst ``Prod.mk [0, 0]) Ts.head! (tupleType (T' :: Ts')) v (tuple (T' :: Ts') vs)
  | _, v :: _ => v
  | _, [] => mkConst ``Unit.unit
/-- the projections -/
def tupleProjs (Ts : List Expr) : Array Expr :=
  let D := tupleType Ts
  (go Ts (mkBVar 0)).toArray.map (.lam `d D · .default)
where go (Ts : List Expr) (e : Expr) : List Expr :=
  match Ts with
  | [] => []
  | [_] => [e]
  | _ :: Ts => .proj ``Prod 0 e :: go Ts (.proj ``Prod 1 e)

/-- `fun rec tag row => …`, the value that a cell represents, and the default value -/
def Types.mkCell (X : Types) : MetaM (Expr × Expr) := do
  let bs ← X.boxed.get
  let Ts := (bs.map (·.type)).toList
  let ds ← Ts.mapM X.default
  let d0 := tuple Ts ds
  let f ← withLocalDeclD `rec (← mkArrow natE X.D) fun rec =>
    withLocalDeclD `t natE fun t => withLocalDeclD `r (mkApp (mkConst ``List [0]) natE) fun r => do
      let ptr (i : Nat) (c : Expr) : MetaM Expr := return mkApp5 (mkConst ``ptr) X.D bs[i]!.type X.proj[i]! rec c
      let mut e := d0
      for i in (List.range bs.size).reverse do
        for c in bs[i]!.ctors.reverse do
          let n := (← c.fields.mapM X.nregs).foldl (· + ·) 0
          let rs := (Array.range n).map fun j => mkApp4 (mkConst ``List.getD [0]) natE r (lit (j+1)) (lit 0)
          let v := mkAppN c.fn (← X.decodeFields ptr c.fields rs)
          e := mkApp5 (mkConst ``tagIte) X.D t (lit c.tag) (tuple Ts (ds.set i v)) e
      mkLambdaFVars #[rec, t, r] e
  return (f, d0)

/-- the number of columns of the heap table -/
def Types.cellWidth (X : Types) : MetaM Nat := do
  let mut m := 0
  for b in ← X.boxed.get do
    for c in b.ctors do m := max m ((← c.fields.mapM X.nregs).foldl (· + ·) 0)
  return m + 1

end Tally
