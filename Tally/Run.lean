import Lean
import Tally.Sound

/-!
# Running programs, and finding hints (untrusted)

Nothing in this file matters for soundness: the kernel checks what comes out.
-/
namespace Tally

/-- What a `Code.site` is for. The expressions refer to the registers before the lookup. -/
inductive Site where
  | call (fn : Nat) (args : List Exp)
  /-- the cell with this code -/
  | load (ptr : Exp)
  /-- a cell with these contents -/
  | alloc (tag : Nat) (fields : List Exp)
  deriving Inhabited

/-- the result of a loop -/
structure OutInfo where
  /-- a function from `Env` -/
  g : Lean.Expr
  /-- the registers of the result, if its type can be held in registers -/
  regs : Option (List Exp)
  deriving Inhabited

/-- A function on registers. Its table has the columns time, arguments, results. -/
structure Fn where
  code : Code OutInfo
  sites : Std.HashMap Nat Site
  hints : Nat

instance : Inhabited Fn := ⟨⟨.leaf [], {}, 0⟩⟩

/-- number of tag bits in the code of a cell -/
def tagBits : Nat := 6

structure Heap where
  cells : Array (Array Nat) := #[]
  index : Std.HashMap (Array Nat) Nat := {}

/-- the code of a cell with this tag and these fields -/
def Heap.alloc (H : Heap) (tag : Nat) (fields : List Nat) : Nat × Heap :=
  if fields.isEmpty then (tag, H) else
  let key := (tag :: fields).toArray
  match H.index[key]? with
  | some c => (c, H)
  | none =>
    let c := (H.cells.size + 1) * 2^tagBits + tag
    (c, { cells := H.cells.push (c :: fields).toArray, index := H.index.insert key c })

def Heap.cell (H : Heap) (c : Nat) : List Nat := (H.cells.getD (c / 2^tagBits - 1) #[]).toList

/-- the rows of one function; `sites` holds, for every lookup, the row it used plus 1, or 0 -/
structure Rows where
  cols : Array (Array Nat)
  sites : Array (Array Nat)
  size : Nat := 0
  deriving Inhabited

def Rows.push (R : Rows) (r : List Nat) (used : List (Nat × Nat)) : Rows := Id.run do
  let ⟨cols0, sites0, size⟩ := R
  let mut cols := cols0
  let mut i := 0
  for x in r do
    cols := cols.modify i (·.push x)
    i := i + 1
  -- lookups on the way get their row, the others 0
  let mut sites := sites0.map (·.push 0)
  for (k, j) in used do sites := sites.modify k (·.set! size (j+1))
  return { cols, sites, size := size + 1 }

structure Machine where
  heap : Heap
  rows : Array Rows
  memo : Std.HashMap (Nat × List Nat) Nat := {}
  time : Nat := 0

structure Frame where
  /-- `none` for the code that started the run -/
  fn : Option Nat
  args : List Nat
  env : Env
  code : Code OutInfo
  used : List (Nat × Nat)

def Rows.row (R : Rows) (j : Nat) : List Nat := R.cols.toList.map fun c => c.getD j 0

/-- how a run ended: with a leaf, or with a result -/
inductive Stop where
  | leaf (s : List Nat)
  | out (g : OutInfo) (env : Env)

/-- Runs `code` in `env`, with all calls it needs. Also returns the rows that its own lookups used. -/
partial def run (fns : Array Fn) (sites : Std.HashMap Nat Site) (max : Nat) (M : Machine) (env : Env) (code : Code OutInfo) :
    Except String (Stop × List (Nat × Nat) × Machine) :=
  go M { fn := none, args := [], env, code, used := [] } [] 0
where
  go (M : Machine) (F : Frame) (stack : List Frame) (depth : Nat) : Except String (Stop × List (Nat × Nat) × Machine) :=
    match F.code with
    | .letE e a => go M { F with env := e.eval F.env :: F.env, code := a } stack depth
    | .ite c a b => go M { F with code := if c.eval F.env % 2 = 1 then a else b } stack depth
    | .gate _ a | .assert _ a | .same _ _ a => go M { F with code := a } stack depth
    | .out g => if stack.isEmpty then .ok (.out (g F.env) F.env, F.used, M) else .error "internal: `out` in a function"
    | .site _ len i a =>
      let here : Std.HashMap Nat Site := match F.fn with | some f => (fns[f]!).sites | none => sites
      match here[i]? with
      | none => .error "internal: unknown lookup"
      | some (.load p) =>
        let c := p.eval F.env
        let ys := M.heap.cell c
        go M { F with env := ys ++ List.replicate (len - ys.length) 0 ++ F.env, code := a, used := (i, c / 2^tagBits - 1) :: F.used } stack depth
      | some (.alloc tag es) =>
        let fields := es.map (·.eval F.env)
        let (c, heap) := M.heap.alloc tag fields
        go { M with heap } { F with
          env := c :: fields ++ List.replicate (len - 1 - fields.length) 0 ++ F.env, code := a, used := (i, c / 2^tagBits - 1) :: F.used } stack depth
      | some (.call fn es) =>
        let args := es.map (·.eval F.env)
        match M.memo[(fn, args)]? with
        | some j => go M { F with env := M.rows[fn]!.row j ++ F.env, code := a, used := (i, j) :: F.used } stack depth
        | none =>
          if M.time + depth > max then .error s!"no result after {max} steps (see `tally.maxSteps`)" else
          go M { fn := some fn, args, env := 0 :: args ++ List.replicate (len - 1 - args.length) 0, code := fns[fn]!.code, used := [] } (F :: stack) (depth+1)
    | .leaf es =>
      let res := es.map (·.eval F.env)
      match stack, F.fn with
      | G :: stack, some fn =>
        let time := M.time + 1
        let j := M.rows[fn]!.size
        let r := time :: F.args ++ res
        let M := { M with time, rows := M.rows.modify fn (·.push r F.used), memo := M.memo.insert (fn, F.args) j }
        match G.code with
        | .site _ _ i a => go M { G with env := r ++ G.env, code := a, used := (i, j) :: G.used } stack (depth-1)
        | _ => .error "internal: return to a frame without a call"
      | _, _ => .ok (.leaf res, F.used, M)

/-- the contents of registers for a literal: numbers, and cells that will get their codes when the program runs -/
inductive GReg where
  | val (n : Nat)
  /-- a constructor of a recursive type, by its tag -/
  | cell (tag : Nat) (fields : Array GReg)
  deriving Inhabited

partial def GReg.cells : GReg → Nat
  | .val _ => 0
  | .cell _ fs => fs.foldl (fun n f => n + f.cells) 1

/-- puts the cells of a literal on the heap -/
partial def Heap.addAll (H : Heap) (gs : Array GReg) : Array Nat × Heap :=
  gs.foldl (init := (#[], H)) fun (out, H) g =>
    match g with
    | .val n => (out.push n, H)
    | .cell tag fs =>
      let (rs, H) := H.addAll fs
      let (c, H) := H.alloc tag rs.toList
      (out.push c, H)

/-- the run of a loop -/
structure Trace where
  /-- the states, by column -/
  cols : Array (Array Nat)
  /-- for each lookup, the row that each step used plus 1, or 0 -/
  sites : Array (Array Nat)
  steps : Nat
  last : List Nat
  /-- how the last state returns -/
  out : OutInfo
  env : Env
  used : List (Nat × Nat)

/-- one step of code without lookups -/
def Code.step (env : Env) : Code OutInfo → Option Stop
  | .leaf es => some (.leaf (es.map (·.eval env)))
  | .out g => some (.out (g env) env)
  | .letE e a => a.step (e.eval env :: env)
  | .ite c a b => if c.eval env % 2 = 1 then a.step env else b.step env
  | .gate _ a | .assert _ a | .same _ _ a => a.step env
  | .site .. => none

/-- adds a row to columns -/
def pushRow : (cols : Array (Array Nat)) → List Nat → (i : Nat := 0) → Array (Array Nat)
  | cols, [], _ => cols
  | cols, x :: s, i => pushRow (cols.modify i (·.push x)) s (i+1)

partial def runLoop (fns : Array Fn) (max : Nat) (M : Machine) (fn : Fn) (s : List Nat) : Except String (Trace × Machine) :=
  go M s 0 (s.toArray.map fun _ => #[]) (if fn.sites.isEmpty then #[] else Array.replicate fn.hints #[])
where
  go (M : Machine) (s : List Nat) (k : Nat) (cols sites : Array (Array Nat)) : Except String (Trace × Machine) := do
    if k > max then throw s!"no result after {max} steps (see `tally.maxSteps`)"
    let (r, used, M) ← match fn.code.step s with
      | some r => pure (r, [], M)
      | none => run fns fn.sites max M s fn.code
    let cols := pushRow cols s
    match r with
    | .out g env => return ({ cols, sites, steps := k, last := s, out := g, env, used := used.reverse }, M)
    | .leaf s' =>
      let sites := if sites.isEmpty then sites else Id.run do
        let mut sites := sites.map (·.push 0)
        for (i, j) in used do sites := sites.modify i (·.set! k (j+1))
        return sites
      go M s' (k+1) cols sites

/-! ## Packing -/

/-- packs lanes `lo ≤ i < hi`, `w` bits per entry -/
partial def packColumn (w : Nat) (xs : Array Nat) (lo hi : Nat) : Nat := go lo (hi - lo) where
  go (lo n : Nat) : Nat :=
    if n = 0 then 0 else if n = 1 then xs.getD lo 0 else
      let h := n / 2; go lo h ||| (go (lo + h) (n - h) <<< (w * h))

def bitLen (n : Nat) : Nat := if n = 0 then 0 else n.log2 + 1
def maxOf (xs : Array Nat) : Nat := xs.foldl max 0

/-! ## Networks -/

/-- a network under construction, for `w`-bit lanes; `src` says which row every lane holds, plus 1 -/
structure Plan where
  lanes : Nat
  width : Nat
  src : Array Nat
  layers : Array (Nat × Nat × Layer) := #[]
  bits : Array Nat
  used : Nat := 0
  columns : Array Nat := #[]

/-- bits per hint column -/
def Plan.cap (P : Plan) : Nat := min P.width 62

/-- adds a layer that acts on the lanes `marks` -/
def Plan.add (P : Plan) (y : Layer) (marks : Array Nat) : Plan :=
  if marks.isEmpty then P else
  let P := if P.used = P.cap then
    { P with columns := P.columns.push (packColumn P.width P.bits 0 P.lanes), bits := Array.replicate P.lanes 0, used := 0 } else P
  let b := 1 <<< P.used
  let old := P.src
  let (src, bits) := marks.foldl (init := (P.src, P.bits)) fun (src, bits) i =>
    let bits := bits.set! i (bits[i]! ||| b)
    match y with
    | .shr s | .hi s => (src.set! i (old.getD (i + s) 0), bits)
    | .lo s => (src.set! i (if i < s then 0 else old.getD (i - s) 0), bits)
    | .swap s => ((src.set! i (old.getD (i + s) 0)).set! (i + s) (old.getD i 0), bits)
  { P with src, bits, layers := P.layers.push (P.columns.size, P.used, y), used := P.used + 1 }

/-- moves the rows in lanes `srcs` (increasing) to the lanes 0, 1, … -/
def Plan.compress (P : Plan) (srcs : Array Nat) : Plan := Id.run do
  let mut P := P
  let mut pos := srcs
  let top := bitLen (srcs.back?.getD 0)
  for l in [0:top] do
    let mut marks := #[]
    for r in [0:pos.size] do
      if (srcs[r]! - r) >>> l % 2 = 1 then
        let q := pos[r]! - 1 <<< l
        pos := pos.set! r q
        marks := marks.push q
    P := P.add (.hi (1 <<< l)) marks
  return P

/-- copies the row in lane `rs[j]` to lane `dests[j]`; both are increasing, and `rs` has no gaps -/
def Plan.expand (P : Plan) (dests rs : Array Nat) : Plan := Id.run do
  let mut P := P
  let mut pos := rs
  let top := bitLen (dests.back?.getD 0)
  for l' in [0:top] do
    let l := top - 1 - l'
    let mut marks := #[]
    for j in [0:pos.size] do
      if (dests[j]! - rs[j]!) >>> l % 2 = 1 then
        let q := pos[j]! + 1 <<< l
        pos := pos.set! j q
        if marks.back? != some q then marks := marks.push q
    P := P.add (.lo (1 <<< l)) marks
  return P

/-- A Beneš network: lane `i` receives the row of lane `p[i]`, for a permutation `p` of `2^k` lanes. -/
def Plan.permute (P : Plan) (k : Nat) (p : Array Nat) : Plan := Id.run do
  let n := 2^k
  let mut P := P
  let mut p := p
  let mut outs : Array (Layer × Array Nat) := #[]
  for l' in [0:k] do
    let l := k - 1 - l'
    let d := 1 <<< l
    if l = 0 then
      let mut marks := #[]
      for b in [0:n/2] do if p[2*b]! != 2*b then marks := marks.push (2*b)
      P := P.add (.swap 1) marks
    else
      let mut inv := Array.replicate n 0
      for i in [0:n] do inv := inv.set! p[i]! i
      -- `half[o]`: 1 + the half through which output `o` is routed
      let mut half := Array.replicate n 0
      for o0 in [0:n] do
        if half[o0]! = 0 then
          let mut o := o0
          for _ in [0:n] do
            half := half.set! o 1
            let o' := o ^^^ d
            half := half.set! o' 2
            o := inv[p[o']! ^^^ d]!
            if half[o]! != 0 then break
      let mut ins := #[]
      let mut os := #[]
      let mut q := Array.replicate n 0
      for i in [0:n] do
        if i &&& d = 0 then
          if half[inv[i]!]! = 2 then ins := ins.push i
          let (a, b) := if half[i]! = 1 then (i, i + d) else (i + d, i)
          if half[i]! = 2 then os := os.push i
          -- the item of output `a` arrives in the lower half
          q := q.set! i (p[a]! &&& (n - 1 - d))
          q := q.set! (i + d) (p[b]! ||| d)
      P := P.add (.swap d) ins
      outs := outs.push (.swap d, os)
      p := q
  for (y, m) in outs.reverse do P := P.add y m
  return P

/-- A network that brings row `want[i] - 1` of a table with `m` rows to lane `i`, wherever `want[i] ≠ 0`.
Also returns the rows that arrive (plus 1, or 0 for zeros), for all lanes. -/
def planNet (w m : Nat) (want : Array Nat) : Hint × Array Nat := Id.run do
  let n := want.size
  let start (lanes : Nat) : Plan :=
    { lanes, width := w, src := Array.ofFn (n := max m lanes) fun i => if i.val < m then i.val + 1 else 0, bits := Array.replicate lanes 0 }
  let live := (Array.range n).filter (want[·]! != 0)
  let finish (P : Plan) : Hint × Array Nat :=
    let cols := if P.used = 0 then P.columns else P.columns.push (packColumn w P.bits 0 P.lanes)
    let src := Array.ofFn (n := n) fun i => P.src.getD i.val 0
    (.net P.lanes (P.layers.toList.map fun (c, l, y) => (cols[c]!, l, y)), src)
  if live.isEmpty then return finish (start 1)
  let i0 := live[0]!
  let j0 := want[i0]! - 1
  -- the same distance everywhere
  if j0 ≥ i0 && live.all (fun i => want[i]! - 1 = i + (j0 - i0)) then
    let d := j0 - i0
    let layers := if d = 0 then [] else [(0, 0, Layer.shr d)]
    return (.net 1 layers, Array.ofFn (n := n) fun i => if i.val + d < m then i.val + d + 1 else 0)
  let mut mono := true
  for t in [1:live.size] do
    if want[live[t]!]! < want[live[t-1]!]! then mono := false
  let order := if mono then live else live.qsort fun a b => want[a]! < want[b]! || (want[a]! = want[b]! && a < b)
  -- distinct sources, and for every request the position of its source among them
  let mut srcs := #[]
  let mut rs := #[]
  for i in order do
    let j := want[i]! - 1
    if srcs.back? != some j then srcs := srcs.push j
    rs := rs.push (srcs.size - 1)
  let top := srcs.back?.getD 0 + 1
  if mono then
    let lanes := max n top
    return finish (((start lanes).compress srcs).expand live rs)
  let injective := srcs.size = live.size
  let k := bitLen ((if injective then max n m else n) - 1)
  let N := 2^k
  -- a permutation that brings lane `from` to the lane of the request
  let complete (pairs : Array (Nat × Nat)) : Array Nat := Id.run do
    let mut p := Array.replicate N N
    let mut taken := Array.replicate N false
    for (i, j) in pairs do p := p.set! i j; taken := taken.set! j true
    let mut free := 0
    for i in [0:N] do
      if p[i]! = N then
        while taken[free]! do free := free + 1
        p := p.set! i free
        free := free + 1
    return p
  if injective then
    return finish ((start N).permute k (complete (live.map fun i => (i, want[i]! - 1))))
  let P := ((start (max N top)).compress srcs).expand (Array.range rs.size) rs
  return finish (P.permute k (complete (order.mapIdx fun t i => (i, t))))

/-! ## Hints for arithmetic

The program is evaluated again, column by column, to find the quotients, the sizes of the factors, and
the places that need a `gate`. -/

private def allEq (xs : Array Nat) : Bool := let c := xs.getD 0 0; xs.all (· == c)

/-- how to multiply column `xs` by column `ys` -/
def mulHint (xs ys : Array Nat) : Bool × How :=
  if allEq ys then (false, .const (ys.getD 0 0)) else
  if allEq xs then (true, .const (xs.getD 0 0)) else
  let (w, w') := (bitLen (maxOf xs), bitLen (maxOf ys))
  if w' ≤ w then (false, .bits w') else (true, .bits w)

structure HintCtx where
  v : Nat
  n : Nat
  /-- the columns that each lookup returns -/
  sites : Std.HashMap Nat (Array (Array Nat))

/-- `none` if a value does not fit in its lane -/
abbrev HintM := ReaderT HintCtx <| StateT (Array Hint) <| Except (Option String)

def HintM.set (i : Nat) (h : Hint) : HintM Unit := modify fun H => H.set! i h

private def small (xs : Array Nat) : HintM (Array Nat) := do
  let lim := 2^(← read).v
  if xs.any (· ≥ lim) then throw none else return xs

/-- fills in the hints and returns the column of values, or fails if a value does not fit -/
def Exp.hints (cols : List (Array Nat)) : Exp → HintM (Array Nat)
  | .reg i => return cols.getD i #[]
  | .const c => do small (Array.replicate (← read).n c)
  | .add a b => do small ((← a.hints cols).zipWith (· + ·) (← b.hints cols))
  | .sub a b => return (← a.hints cols).zipWith (· - ·) (← b.hints cols)
  | .mul a b i => do
    let x ← a.hints cols; let y ← b.hints cols
    let (swap, how) := mulHint x y
    HintM.set i (.mul swap how)
    small (x.zipWith (· * ·) y)
  | .div a b i => do quot (← a.hints cols) (← b.hints cols) i
  | .mod a b i => do
    let x ← a.hints cols; let y ← b.hints cols
    discard <| quot x y i
    return x.zipWith (· % ·) y
  | .divPow a j => do let c := 2^j; return (← a.hints cols).map (· / c)
  | .modPow a j => do let c := 2^j; return (← a.hints cols).map (· % c)
  | .land a b => return (← a.hints cols).zipWith (· &&& ·) (← b.hints cols)
  | .lor a b => return (← a.hints cols).zipWith (· ||| ·) (← b.hints cols)
  | .xor a b => return (← a.hints cols).zipWith (· ^^^ ·) (← b.hints cols)
  | .le a b => return (← a.hints cols).zipWith (fun x y => if x ≤ y then 1 else 0) (← b.hints cols)
  | .eq a b => return (← a.hints cols).zipWith (fun x y => if x = y then 1 else 0) (← b.hints cols)
  | .sel c a b => do
    let z ← c.hints cols; let x ← a.hints cols; let y ← b.hints cols
    return (z.zip (x.zip y)).map fun (z, x, y) => if z % 2 = 1 then x else y
where
  quot (x y : Array Nat) (i : Nat) : HintM (Array Nat) := do
    let q := x.zipWith (· / ·) y
    let (swap, how) := mulHint q y
    HintM.set i (.quot (packColumn ((← read).v + 1) q 0 q.size) swap how)
    return q

/-- `m` marks the rows that reach this part -/
def Code.hints {α : Type} (cols : List (Array Nat)) (m : Array Bool) : Code α → HintM Unit
  | .leaf es => for e in es do discard <| e.hints cols
  | .out _ => return
  | .letE e a => do a.hints ((← e.hints cols) :: cols) m
  | .ite c a b => do
    let x ← c.hints cols
    a.hints cols (m.zipWith (fun m x => m && x % 2 = 1) x)
    b.hints cols (m.zipWith (fun m x => m && x % 2 != 1) x)
  | .gate i a => do
    let s ← get
    try a.hints cols m
    catch e =>
      if e.isSome then throw e
      set s
      HintM.set i (.gate true)
      a.hints (cols.map fun c => c.zipWith (fun x b => if b then x else 0) m) m
  | .same x y a => do discard <| x.hints cols; discard <| y.hints cols; a.hints cols m
  | .assert c a => do discard <| c.hints cols; a.hints cols m
  | .site _ _ i a => do
    let some Y := (← read).sites[i]? | throw (some "internal: lookup without columns")
    a.hints (Y.toList ++ cols) m

/-- the lookups in a program: position of the hint, and the table -/
def Code.lookups {α : Type} : Code α → List (Nat × Nat)
  | .leaf _ | .out _ => []
  | .letE _ a | .gate _ a | .assert _ a | .same _ _ a => a.lookups
  | .ite _ a b => a.lookups ++ b.lookups
  | .site t _ i a => (i, t) :: a.lookups

/-- a width that the constants and powers in an expression need -/
def Exp.minWidth : Exp → Nat
  | .reg _ => 0
  | .const c => bitLen c
  | .add a b | .sub a b | .land a b | .lor a b | .xor a b | .le a b | .eq a b | .mul a b _ | .div a b _ | .mod a b _ => max a.minWidth b.minWidth
  | .divPow a j | .modPow a j => max a.minWidth j
  | .sel c a b => max c.minWidth (max a.minWidth b.minWidth)

def Code.minWidth {α : Type} : Code α → Nat
  | .leaf es => es.foldl (fun m e => max m e.minWidth) 0
  | .out _ => 0
  | .letE e a | .assert e a => max e.minWidth a.minWidth
  | .same x y a => max x.minWidth (max y.minWidth a.minWidth)
  | .ite c a b => max c.minWidth (max a.minWidth b.minWidth)
  | .gate _ a | .site _ _ _ a => a.minWidth

def Code.hasLeaf {α : Type} : Code α → Bool
  | .leaf _ => true
  | .out _ => false
  | .letE _ a | .gate _ a | .assert _ a | .same _ _ a | .site _ _ _ a => a.hasLeaf
  | .ite _ a b => a.hasLeaf || b.hasLeaf

end Tally
