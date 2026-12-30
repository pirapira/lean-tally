import Tally.Vec
import Std.Data.TreeMap
import Std.Data.TreeSet

/-!
# `Std.TreeMap` and `Std.TreeSet`

A `Std.TreeMap` contains proofs, and its values may depend on its keys. `tally` holds a plain tree instead, and
`MapTree.map` says which map it stands for. Trees that are not balanced or not ordered stand for the empty map.
`MapTree.ok` checks this; the check of a tree uses the results for its subtrees, which are in the tables already.

The operations below are the usual ones on weight-balanced trees. The theorems `impl_…` prove that they build the same
trees as the functions of the standard library.
-/
namespace Tally
open Std Std.DTreeMap.Internal

inductive MapTree (α β : Type) where
  | leaf
  | node (size : Nat) (key : α) (val : β) (l r : MapTree α β)

variable {α β δ : Type}
namespace MapTree

/-- the tree in the standard library -/
def impl : MapTree α β → Impl α (fun _ => β)
  | leaf => .leaf
  | node n k x l r => .inner n k x l.impl r.impl

@[tally_eqn] def size : MapTree α β → Nat
  | leaf => 0
  | node n _ _ _ _ => n

@[simp] theorem size_impl (t : MapTree α β) : t.impl.size = t.size := by cases t <;> rfl

/-! ## Operations -/

def mk (k : α) (x : β) (l r : MapTree α β) : MapTree α β := node (l.size + 1 + r.size) k x l r

/-- `mk k x l r`, with a rotation if one side is more than three times as big as the other -/
@[tally_eqn] def bal (k : α) (x : β) (l r : MapTree α β) : MapTree α β :=
  if l.size + r.size ≤ 1 then mk k x l r
  else if 3 * l.size < r.size then
    match r with
    | leaf => leaf
    | node _ rk rx rl rr =>
      if rl.size < 2 * rr.size then mk rk rx (mk k x l rl) rr else
      match rl with
      | leaf => mk rk rx (mk k x l leaf) rr
      | node _ mk' mx ml mr => mk mk' mx (mk k x l ml) (mk rk rx mr rr)
  else if 3 * r.size < l.size then
    match l with
    | leaf => leaf
    | node _ lk lx ll lr =>
      if lr.size < 2 * ll.size then mk lk lx ll (mk k x lr r) else
      match lr with
      | leaf => mk lk lx ll (mk k x leaf r)
      | node _ mk' mx ml mr => mk mk' mx (mk lk lx ll ml) (mk k x mr r)
  else mk k x l r

/-- an entry, and the other entries -/
structure Popped (α β : Type) where
  key : α
  val : β
  rest : MapTree α β

def popMin (k : α) (x : β) (l r : MapTree α β) : Popped α β :=
  match l with
  | leaf => ⟨k, x, r⟩
  | node _ lk lx ll lr => match popMin lk lx ll lr with
    | ⟨k', x', l'⟩ => ⟨k', x', bal k x l' r⟩

def popMax (k : α) (x : β) (l r : MapTree α β) : Popped α β :=
  match r with
  | leaf => ⟨k, x, l⟩
  | node _ rk rx rl rr => match popMax rk rx rl rr with
    | ⟨k', x', r'⟩ => ⟨k', x', bal k x l r'⟩

def glue (l r : MapTree α β) : MapTree α β :=
  match l with
  | leaf => r
  | node m lk lx ll lr => match r with
    | leaf => l
    | node n rk rx rl rr =>
      if m < n then match popMin rk rx rl rr with
        | ⟨k, x, r'⟩ => bal k x l r'
      else match popMax lk lx ll lr with
        | ⟨k, x, l'⟩ => bal k x l' r

section
variable (cmp : α → α → Ordering)

def insert (k : α) (x : β) : MapTree α β → MapTree α β
  | leaf => node 1 k x leaf leaf
  | node n k' x' l r => match cmp k k' with
    | .lt => bal k' x' (insert k x l) r
    | .gt => bal k' x' l (insert k x r)
    | .eq => node n k x l r

def erase (k : α) : MapTree α β → MapTree α β
  | leaf => leaf
  | node _ k' x' l r => match cmp k k' with
    | .lt => bal k' x' (erase k l) r
    | .gt => bal k' x' l (erase k r)
    | .eq => glue l r

def alter (k : α) (f : Option β → Option β) : MapTree α β → MapTree α β
  | leaf => match f none with
    | none => leaf
    | some x => node 1 k x leaf leaf
  | node n k' x' l r => match cmp k k' with
    | .lt => bal k' x' (alter k f l) r
    | .gt => bal k' x' l (alter k f r)
    | .eq => match f (some x') with
      | none => glue l r
      | some x => node n k x l r

def modify (k : α) (f : β → β) : MapTree α β → MapTree α β
  | leaf => leaf
  | node n k' x' l r => match cmp k k' with
    | .lt => node n k' x' (modify k f l) r
    | .gt => node n k' x' l (modify k f r)
    | .eq => node n k (f x') l r

/-- the entry with key `k` -/
def find (k : α) : MapTree α β → Option (α × β)
  | leaf => none
  | node _ k' x' l r => match cmp k k' with
    | .lt => find k l
    | .gt => find k r
    | .eq => some (k', x')
end

def first : MapTree α β → Option (α × β)
  | leaf => none
  | node _ k x l _ => match l with
    | leaf => some (k, x)
    | node .. => l.first

def last : MapTree α β → Option (α × β)
  | leaf => none
  | node _ k x _ r => match r with
    | leaf => some (k, x)
    | node .. => r.last

/-- the entries, in front of `acc` -/
def entries : MapTree α β → List (α × β) → List (α × β)
  | leaf, acc => acc
  | node _ k x l r, acc => l.entries ((k, x) :: r.entries acc)

def list (t : MapTree α β) : List (α × β) := t.entries []

/-! ## The same trees as in the standard library -/

@[simp] theorem impl_mk (k : α) (x : β) (l r : MapTree α β) : (mk k x l r).impl = Impl.bin k x l.impl r.impl := by
  simp [mk, impl, Impl.bin]

theorem impl_bal (k : α) (x : β) (l r : MapTree α β) : (bal k x l r).impl = Impl.balanceₘ k x l.impl r.impl := by
  rw [bal.eq_def, Impl.balanceₘ]
  by_cases h1 : l.size + r.size ≤ 1
  · rw [ite_eq_left h1, ite_eq_left (by simpa using h1)]; exact impl_mk ..
  have h1' : ¬ l.impl.size + r.impl.size ≤ 1 := by simpa using h1
  rw [ite_eq_right h1, ite_eq_right h1']
  by_cases h2 : 3 * l.size < r.size
  · rw [ite_eq_left h2, dite_eq_left (by simpa [delta] using h2)]
    cases r with
    | leaf => simp [size] at h2
    | node n rk rx rl rr =>
      simp only [impl, Impl.rotateL, size_impl, ratio]
      split
      · simp [Impl.singleL]
      · cases rl <;> simp [impl, Impl.singleL, Impl.doubleL]
  have h2' : ¬ r.impl.size > delta * l.impl.size := by simpa [delta] using h2
  rw [ite_eq_right h2, dite_eq_right h2']
  by_cases h3 : 3 * r.size < l.size
  · rw [ite_eq_left h3, dite_eq_left (by simpa [delta] using h3)]
    cases l with
    | leaf => simp [size] at h3
    | node n lk lx ll lr =>
      simp only [impl, Impl.rotateR, size_impl, ratio]
      split
      · simp [Impl.singleR]
      · cases lr <;> simp [impl, Impl.singleR, Impl.doubleR]
  · rw [ite_eq_right h3, dite_eq_right (by simpa [delta] using h3)]; exact impl_mk ..

theorem balance_eq {k : α} {x : β} {l r : Impl α fun _ => β} {hl hr h} : Impl.balance k x l r hl hr h = Impl.balanceₘ k x l r := by
  rw [Impl.balance_eq_balance!, Impl.balance!_eq_balanceₘ hl hr h]
theorem balanceLErase_eq {k : α} {x : β} {l r : Impl α fun _ => β} {hl hr h} : Impl.balanceLErase k x l r hl hr h = Impl.balanceₘ k x l r := by
  rw [Impl.balanceLErase_eq_balanceL!, Impl.balanceL!_eq_balance! hl hr h, Impl.balance!_eq_balanceₘ hl hr (.inl h)]
theorem balanceRErase_eq {k : α} {x : β} {l r : Impl α fun _ => β} {hl hr h} : Impl.balanceRErase k x l r hl hr h = Impl.balanceₘ k x l r := by
  rw [Impl.balanceRErase_eq_balanceR!, Impl.balanceR!_eq_balance! hl hr h, Impl.balance!_eq_balanceₘ hl hr (.inr h)]
theorem balanceL_eq {k : α} {x : β} {l r : Impl α fun _ => β} {hl hr h} : Impl.balanceL k x l r hl hr h = Impl.balanceₘ k x l r := by
  rw [Impl.balanceL_eq_balanceLErase, balanceLErase_eq]
theorem balanceR_eq {k : α} {x : β} {l r : Impl α fun _ => β} {hl hr h} : Impl.balanceR k x l r hl hr h = Impl.balanceₘ k x l r := by
  rw [Impl.balanceR_eq_balanceRErase, balanceRErase_eq]

theorem impl_popMin (l : MapTree α β) : ∀ (k : α) (x : β) (r : MapTree α β) (hl hr h),
    (Impl.minView k x l.impl r.impl hl hr h).k = (popMin k x l r).key ∧ (Impl.minView k x l.impl r.impl hl hr h).v = (popMin k x l r).val ∧
    (Impl.minView k x l.impl r.impl hl hr h).tree.impl = (popMin k x l r).rest.impl := by
  induction l with
  | leaf => intros; exact ⟨rfl, rfl, rfl⟩
  | node n lk lx ll lr ih _ =>
    intro k x r hl hr h
    have hl' := Impl.balanced_inner_iff.mp hl
    obtain ⟨h1, h2, h3⟩ := ih lk lx lr hl'.1 hl'.2.1 hl'.2.2.1
    refine ⟨h1, h2, ?_⟩
    simp only [impl, popMin, impl_bal, ← h3]
    exact balanceRErase_eq

theorem impl_popMax (r : MapTree α β) : ∀ (k : α) (x : β) (l : MapTree α β) (hl hr h),
    (Impl.maxView k x l.impl r.impl hl hr h).k = (popMax k x l r).key ∧ (Impl.maxView k x l.impl r.impl hl hr h).v = (popMax k x l r).val ∧
    (Impl.maxView k x l.impl r.impl hl hr h).tree.impl = (popMax k x l r).rest.impl := by
  induction r with
  | leaf => intros; exact ⟨rfl, rfl, rfl⟩
  | node n rk rx rl rr _ ih =>
    intro k x l hl hr h
    have hr' := Impl.balanced_inner_iff.mp hr
    obtain ⟨h1, h2, h3⟩ := ih rk rx rl hr'.1 hr'.2.1 hr'.2.2.1
    refine ⟨h1, h2, ?_⟩
    simp only [impl, popMax, impl_bal, ← h3]
    exact balanceLErase_eq

theorem impl_glue (l r : MapTree α β) (hl hr h) : Impl.glue l.impl r.impl hl hr h = (glue l r).impl := by
  cases l with
  | leaf => rfl
  | node m lk lx ll lr => cases r with
    | leaf => rfl
    | node n rk rx rl rr =>
      have hl' := Impl.balanced_inner_iff.mp hl
      have hr' := Impl.balanced_inner_iff.mp hr
      simp only [impl, Impl.glue, glue]
      split
      · obtain ⟨h1, h2, h3⟩ := impl_popMin rl rk rx rr hr'.1 hr'.2.1 hr'.2.2.1
        rw [impl_bal, ← h1, ← h2, ← h3]; exact balanceLErase_eq
      · obtain ⟨h1, h2, h3⟩ := impl_popMax lr lk lx ll hl'.1 hl'.2.1 hl'.2.2.1
        rw [impl_bal, ← h1, ← h2, ← h3]; exact balanceRErase_eq

section
variable [Ord α] (k : α) (x : β) (t : MapTree α β)

theorem impl_insert (h) : (Impl.insert k x t.impl h).impl = (t.insert compare k x).impl := by
  induction t with
  | leaf => rfl
  | node n k' x' l r ihl ihr =>
    have h' := Impl.balanced_inner_iff.mp h
    simp only [impl, Impl.insert, insert]
    split <;> rename_i e <;> simp only [e]
    · rw [impl_bal, ← ihl h'.1]; exact balanceL_eq
    · rw [impl_bal, ← ihr h'.2.1]; exact balanceR_eq
    · rfl

theorem impl_erase (h) : (Impl.erase k t.impl h).impl = (t.erase compare k).impl := by
  induction t with
  | leaf => rfl
  | node n k' x' l r ihl ihr =>
    have h' := Impl.balanced_inner_iff.mp h
    simp only [impl, Impl.erase, erase]
    split <;> rename_i e <;> simp only [e]
    · rw [impl_bal, ← ihl h'.1]; exact balanceRErase_eq
    · rw [impl_bal, ← ihr h'.2.1]; exact balanceLErase_eq
    · exact impl_glue ..

theorem impl_alter (f : Option β → Option β) (h) : (Impl.Const.alter k f t.impl h).impl = (t.alter compare k f).impl := by
  induction t with
  | leaf =>
    simp only [impl, Impl.Const.alter, alter]
    split <;> rename_i e <;> simp only [e, impl]
  | node n k' x' l r ihl ihr =>
    have h' := Impl.balanced_inner_iff.mp h
    simp only [impl, Impl.Const.alter, alter]
    split <;> rename_i e <;> simp only [e]
    · rw [impl_bal, ← ihl h'.1]; exact balance_eq
    · rw [impl_bal, ← ihr h'.2.1]; exact balance_eq
    · split <;> rename_i e <;> simp only [e]
      · exact impl_glue ..
      · rfl

theorem impl_modify (f : β → β) : Impl.Const.modify k f t.impl = (t.modify compare k f).impl := by
  induction t with
  | leaf => rfl
  | node n k' x' l r ihl ihr =>
    simp only [impl, Impl.Const.modify, modify]
    split <;> rename_i e <;> simp only [e, impl, ihl, ihr]

theorem get?_impl : Impl.Const.get? t.impl k = (t.find compare k).map (·.2) := by
  induction t with
  | leaf => rfl
  | node n k' x' l r ihl ihr =>
    simp only [impl, Impl.Const.get?, find]
    split <;> rename_i e <;> simp only [e, ihl, ihr, Option.map]

theorem contains_impl : t.impl.contains k = (t.find compare k).isSome := by
  induction t with
  | leaf => rfl
  | node n k' x' l r ihl ihr =>
    simp only [impl, Impl.contains, find]
    split <;> rename_i e <;> simp only [e, ihl, ihr, Option.isSome]

theorem getD_impl (d : β) : Impl.Const.getD t.impl k d = match t.find compare k with | none => d | some e => e.2 := by
  induction t with
  | leaf => rfl
  | node n k' x' l r ihl ihr =>
    simp only [impl, Impl.Const.getD, find]
    split <;> rename_i e <;> simp only [e, ihl, ihr]

theorem get!_impl [Inhabited β] : Impl.Const.get! t.impl k = match t.find compare k with | none => default | some e => e.2 := by
  induction t with
  | leaf => rfl
  | node n k' x' l r ihl ihr =>
    simp only [impl, Impl.Const.get!, find]
    split <;> rename_i e <;> simp only [e, ihl, ihr]

theorem getKey?_impl : t.impl.getKey? k = (t.find compare k).map (·.1) := by
  induction t with
  | leaf => rfl
  | node n k' x' l r ihl ihr =>
    simp only [impl, Impl.getKey?, find]
    split <;> rename_i e <;> simp only [e, ihl, ihr, Option.map]
end

theorem minEntry?_impl (t : MapTree α β) : Impl.Const.minEntry? t.impl = t.first := by
  induction t with
  | leaf => simp [impl, first, Impl.Const.minEntry?]
  | node n k x l r ih => cases l with
    | leaf => simp [impl, first, Impl.Const.minEntry?]
    | node => simpa only [impl, Impl.Const.minEntry?, first] using ih
theorem maxEntry?_impl (t : MapTree α β) : Impl.Const.maxEntry? t.impl = t.last := by
  induction t with
  | leaf => simp [impl, last, Impl.Const.maxEntry?]
  | node n k x l r _ ih => cases r with
    | leaf => simp [impl, last, Impl.Const.maxEntry?]
    | node => simpa only [impl, Impl.Const.maxEntry?, last] using ih
theorem minKey?_impl (t : MapTree α β) : t.impl.minKey? = t.first.map (·.1) := by
  induction t with
  | leaf => simp [impl, first, Impl.minKey?]
  | node n k x l r ih => cases l with
    | leaf => simp [impl, first, Impl.minKey?]
    | node => simpa only [impl, Impl.minKey?, first] using ih
theorem maxKey?_impl (t : MapTree α β) : t.impl.maxKey? = t.last.map (·.1) := by
  induction t with
  | leaf => simp [impl, last, Impl.maxKey?]
  | node n k x l r _ ih => cases r with
    | leaf => simp [impl, last, Impl.maxKey?]
    | node => simpa only [impl, Impl.maxKey?, last] using ih

theorem entries_eq (t : MapTree α β) : ∀ acc, t.entries acc = t.list ++ acc := by
  induction t with
  | leaf => intro acc; rfl
  | node n k x l r ihl ihr => intro acc; simp only [list, entries]; rw [ihl, ihr, ihl (_ :: r.entries []), ihr []]; simp

theorem list_node (n : Nat) (k : α) (x : β) (l r : MapTree α β) : (node n k x l r).list = l.list ++ (k, x) :: r.list := by
  rw [list, entries, entries_eq, entries_eq r, List.append_nil]

theorem toListModel_impl (t : MapTree α β) : t.impl.toListModel = t.list.map fun e => ⟨e.1, e.2⟩ := by
  induction t with
  | leaf => rfl
  | node n k x l r ihl ihr => simp only [impl, Impl.toListModel, list_node, ihl, ihr]; simp

theorem first_eq (t : MapTree α β) : t.first = t.list.head? := by
  induction t with
  | leaf => rfl
  | node n k x l r ih => cases l with
    | leaf => rfl
    | node n' k' x' l' r' =>
      rw [list_node]; simp only [first] at ih ⊢; rw [ih]
      simp [list_node]
theorem last_eq (t : MapTree α β) : t.last = t.list.getLast? := by
  induction t with
  | leaf => rfl
  | node n k x l r _ ih => cases r with
    | leaf => rw [list_node]; simp [last, list, entries]
    | node n' k' x' l' r' =>
      rw [list_node]; simp only [last] at ih ⊢; rw [ih]
      simp [list_node, List.getLast?_append, List.getLast?_cons]

/-! ## The map of a tree -/

/-- Is the tree balanced and ordered? -/
def ok (cmp : α → α → Ordering) : MapTree α β → Bool
  | leaf => true
  | node n k _ l r =>
    l.ok cmp && r.ok cmp && Nat.beq n (l.size + 1 + r.size) &&
    (Nat.ble (l.size + r.size) 1 || (Nat.ble l.size (3 * r.size) && Nat.ble r.size (3 * l.size))) &&
    (match l.last with | none => true | some e => cmp e.1 k matches .lt) && (match r.first with | none => true | some e => cmp k e.1 matches .lt)

theorem ok_iff [Ord α] [TransOrd α] (t : MapTree α β) : t.ok compare = true ↔ t.impl.Balanced ∧ t.impl.Ordered := by
  have lt : ∀ o : Ordering, (o matches .lt) = true ↔ o = .lt := by intro o; cases o <;> simp
  simp only [Impl.Ordered, toListModel_impl, List.pairwise_map]
  induction t with
  | leaf => simp [ok, impl, list, entries, Impl.Balanced.leaf]
  | node n k x l r ihl ihr =>
    rw [impl, Impl.balanced_inner_iff, list_node, List.pairwise_append, List.pairwise_cons]
    simp only [ok, Bool.and_eq_true, ihl, ihr, Nat.beq_eq, Bool.or_eq_true, Nat.ble_eq, size_impl, Impl.BalancedAtRoot, delta]
    have hl : (match l.last with | none => true | some e => compare e.1 k matches .lt) = true ↔ ∀ e, l.last = some e → compare e.1 k = .lt := by
      cases l.last <;> simp [lt]
    have hr : (match r.first with | none => true | some e => compare k e.1 matches .lt) = true ↔ ∀ e, r.first = some e → compare k e.1 = .lt := by
      cases r.first <;> simp [lt]
    rw [hl, hr, last_eq, first_eq]
    constructor
    · rintro ⟨⟨⟨⟨⟨⟨bl, ol⟩, br, or⟩, hn⟩, hb⟩, h1⟩, h2⟩
      have hl' : ∀ a ∈ l.list, compare a.1 k = .lt := by
        intro a ha
        cases e : l.list.getLast? with
        | none => rw [List.getLast?_eq_none_iff] at e; rw [e] at ha; cases ha
        | some m =>
          obtain ⟨ys, e'⟩ := List.getLast?_eq_some_iff.mp e
          rw [e', List.mem_append, List.mem_singleton] at ha
          rcases ha with ha | rfl
          · rw [e', List.pairwise_append] at ol
            exact TransCmp.lt_trans (ol.2.2 a ha m (by simp)) (h1 m e)
          · exact h1 _ e
      have hr' : ∀ a ∈ r.list, compare k a.1 = .lt := by
        intro a ha
        cases e : r.list with
        | nil => rw [e] at ha; cases ha
        | cons m ys =>
          have hm := h2 m (by rw [e]; rfl)
          rw [e, List.mem_cons] at ha
          rcases ha with rfl | ha
          · exact hm
          · rw [e, List.pairwise_cons] at or
            exact TransCmp.lt_trans hm (or.1 a ha)
      refine ⟨⟨bl, br, hb, hn⟩, ol, ⟨hr', or⟩, fun a ha b hb => ?_⟩
      rcases List.mem_cons.mp hb with rfl | hb
      · exact hl' a ha
      · exact TransCmp.lt_trans (hl' a ha) (hr' b hb)
    · rintro ⟨⟨bl, br, hb, hn⟩, ol, ⟨hr', or⟩, hlr⟩
      exact ⟨⟨⟨⟨⟨⟨bl, ol⟩, br, or⟩, hn⟩, hb⟩, fun e he => hlr e (List.mem_of_getLast? he) (k, x) (List.mem_cons_self ..)⟩,
        fun e he => hr' e (List.mem_of_head? he)⟩

/-- the map that a tree stands for -/
@[tally_view] def map (cmp : α → α → Ordering) [TransCmp cmp] (t : MapTree α β) : TreeMap α β cmp :=
  if h : t.ok cmp = true then
    letI : Ord α := ⟨cmp⟩
    ⟨⟨t.impl, .wf (t.ok_iff.mp h).1 (t.ok_iff.mp h).2⟩⟩
  else ∅

/-- the tree, or the empty tree if `t` is not in order -/
def good (cmp : α → α → Ordering) (t : MapTree α β) : MapTree α β := if t.ok cmp then t else leaf

section
variable (cmp : α → α → Ordering) [TransCmp cmp] (t : MapTree α β)

omit [TransCmp cmp] in
theorem good_ok : (t.good cmp).ok cmp = true := by
  rw [good]; split
  · assumption
  · rfl

theorem inner_map : (t.map cmp).inner.inner = (t.good cmp).impl := by
  rw [map, good]
  by_cases h : t.ok cmp = true
  · rw [dite_eq_left h, ite_eq_left h]
  · rw [dite_eq_right h, ite_eq_right h]; rfl

variable {cmp t}
theorem eq_map {m : TreeMap α β cmp} (h : m.inner.inner = t.impl) : m = t.map cmp := by
  letI : Ord α := ⟨cmp⟩
  have w : t.impl.WF := h ▸ m.inner.wf
  have o : t.ok cmp = true := t.ok_iff.mpr ⟨w.balanced, w.ordered⟩
  rw [map, dite_eq_left o]
  obtain ⟨⟨i, hi⟩⟩ := m
  cases h; rfl

variable (cmp t) (k : α) (x : β)
end
end MapTree

open MapTree
section
variable (cmp : α → α → Ordering) [TransCmp cmp] (t u : MapTree α β) (k : α) (x : β)

@[tally_rule] theorem map_empty : (TreeMap.empty : TreeMap α β cmp) = leaf.map cmp := eq_map rfl
@[tally_rule] theorem map_emptyColl : (EmptyCollection.emptyCollection : TreeMap α β cmp) = leaf.map cmp := eq_map rfl
@[tally_rule] theorem map_insert : (t.map cmp).insert k x = ((t.good cmp).insert cmp k x).map cmp := by
  letI : Ord α := ⟨cmp⟩
  have h : ∀ (i : Impl α fun _ => β) (hi), i = (t.good cmp).impl → (Impl.insert k x i hi).impl = ((t.good cmp).insert cmp k x).impl := by
    rintro _ hi rfl; exact impl_insert k x _ hi
  exact eq_map (h _ _ (inner_map cmp t))
@[tally_rule] theorem map_erase : (t.map cmp).erase k = ((t.good cmp).erase cmp k).map cmp := by
  letI : Ord α := ⟨cmp⟩
  have h : ∀ (i : Impl α fun _ => β) (hi), i = (t.good cmp).impl → (Impl.erase k i hi).impl = ((t.good cmp).erase cmp k).impl := by
    rintro _ hi rfl; exact impl_erase k _ hi
  exact eq_map (h _ _ (inner_map cmp t))
@[tally_rule] theorem map_alter (f : Option β → Option β) : (t.map cmp).alter k f = ((t.good cmp).alter cmp k f).map cmp := by
  letI : Ord α := ⟨cmp⟩
  have h : ∀ (i : Impl α fun _ => β) (hi), i = (t.good cmp).impl → (Impl.Const.alter k f i hi).impl = ((t.good cmp).alter cmp k f).impl := by
    rintro _ hi rfl; exact impl_alter k _ f hi
  exact eq_map (h _ _ (inner_map cmp t))
@[tally_rule] theorem map_modify (f : β → β) : (t.map cmp).modify k f = ((t.good cmp).modify cmp k f).map cmp := by
  letI : Ord α := ⟨cmp⟩
  have h : ∀ i : Impl α fun _ => β, i = (t.good cmp).impl → Impl.Const.modify k f i = ((t.good cmp).modify cmp k f).impl := by
    rintro _ rfl; exact impl_modify k _ f
  exact eq_map (h _ (inner_map cmp t))

@[tally_rule] theorem map_get? : (t.map cmp).get? k = ((t.good cmp).find cmp k).map (·.2) := by
  letI : Ord α := ⟨cmp⟩
  exact (congrArg (Impl.Const.get? · k) (inner_map cmp t)).trans (get?_impl k _)
@[tally_rule] theorem map_getElem? : (t.map cmp)[k]? = ((t.good cmp).find cmp k).map (·.2) := map_get? cmp t k
@[tally_rule] theorem map_contains : (t.map cmp).contains k = ((t.good cmp).find cmp k).isSome := by
  letI : Ord α := ⟨cmp⟩
  exact (congrArg (Impl.contains k ·) (inner_map cmp t)).trans (contains_impl k _)
@[tally_rule] theorem map_mem : (k ∈ t.map cmp) = (((t.good cmp).find cmp k).isSome = true) := by
  rw [← map_contains]; exact propext TreeMap.mem_iff_contains
@[tally_rule] theorem map_getD (d : β) : (t.map cmp).getD k d = match (t.good cmp).find cmp k with | none => d | some e => e.2 := by
  letI : Ord α := ⟨cmp⟩
  exact (congrArg (Impl.Const.getD · k d) (inner_map cmp t)).trans (getD_impl k _ d)
@[tally_rule] theorem map_get! [Inhabited β] : (t.map cmp).get! k = match (t.good cmp).find cmp k with | none => default | some e => e.2 := by
  letI : Ord α := ⟨cmp⟩
  exact (congrArg (Impl.Const.get! · k) (inner_map cmp t)).trans (get!_impl k _)
@[tally_rule] theorem map_getElem! [Inhabited β] : (t.map cmp)[k]! = match (t.good cmp).find cmp k with | none => default | some e => e.2 :=
  map_get! cmp t k
@[tally_rule] theorem map_get [Inhabited β] (h) : (t.map cmp).get k h = match (t.good cmp).find cmp k with | none => default | some e => e.2 := by
  rw [← map_get!]; exact TreeMap.getElem_eq_getElem! (a := k) (h := h)
@[tally_rule] theorem map_getElem [Inhabited β] (h : k ∈ t.map cmp) : (t.map cmp)[k] = match (t.good cmp).find cmp k with | none => default | some e => e.2 :=
  map_get cmp t k h
@[tally_rule] theorem map_getKey? : (t.map cmp).getKey? k = ((t.good cmp).find cmp k).map (·.1) := by
  letI : Ord α := ⟨cmp⟩
  exact (congrArg (Impl.getKey? · k) (inner_map cmp t)).trans (getKey?_impl k _)

@[tally_rule] theorem map_insertIfNew : (t.map cmp).insertIfNew k x =
    (if ((t.good cmp).find cmp k).isSome then t.good cmp else (t.good cmp).insert cmp k x).map cmp := by
  letI : Ord α := ⟨cmp⟩
  have h : ∀ (i : Impl α fun _ => β) (hi), i = (t.good cmp).impl → (Impl.insertIfNew k x i hi).impl =
      (if ((t.good cmp).find cmp k).isSome then t.good cmp else (t.good cmp).insert cmp k x).impl := by
    rintro _ hi rfl
    simp only [Impl.insertIfNew, contains_impl]
    show (if ((t.good cmp).find cmp k).isSome = true then _ else _ : Impl.SizedBalancedTree _ _ _ _).impl = _
    split
    · rfl
    · exact impl_insert k x _ hi
  exact eq_map (h _ _ (inner_map cmp t))

@[tally_rule] theorem map_size : (t.map cmp).size = (t.good cmp).size := (congrArg Impl.size (inner_map cmp t)).trans (size_impl _)
@[tally_rule] theorem map_isEmpty : (t.map cmp).isEmpty = match t.good cmp with | leaf => true | node .. => false :=
  (congrArg Impl.isEmpty (inner_map cmp t)).trans (by cases t.good cmp <;> rfl)

@[tally_rule] theorem map_toList : (t.map cmp).toList = (t.good cmp).list := by
  have h : (t.map cmp).toList = Impl.Const.toList (t.map cmp).inner.inner := rfl
  rw [h, inner_map, Impl.Const.toList_eq_toListModel_map, toListModel_impl, List.map_map]
  exact List.map_id _
@[tally_rule] theorem map_foldl (f : δ → α → β → δ) (b : δ) : (t.map cmp).foldl f b = (t.good cmp).list.foldl (fun b e => f b e.1 e.2) b := by
  rw [TreeMap.foldl_eq_foldl_toList, map_toList]
@[tally_rule] theorem map_foldr (f : α → β → δ → δ) (b : δ) : (t.map cmp).foldr f b = (t.good cmp).list.foldr (fun e b => f e.1 e.2 b) b := by
  rw [TreeMap.foldr_eq_foldr_toList, map_toList]
@[tally_rule] theorem map_keys : (t.map cmp).keys = (t.good cmp).list.map (·.1) := by
  rw [← map_toList, TreeMap.map_fst_toList_eq_keys]
@[tally_rule] theorem map_values : (t.map cmp).values = (t.good cmp).list.map (·.2) := by
  have h : (t.map cmp).values = Impl.values (t.map cmp).inner.inner := rfl
  rw [h, inner_map, Impl.values_eq_map_snd, toListModel_impl]; simp
@[tally_rule] theorem map_forIn {m : Type → Type} [Monad m] [LawfulMonad m] (f : α × β → δ → m (ForInStep δ)) (b : δ) :
    ForIn.forIn (t.map cmp) b f = ForIn.forIn (t.good cmp).list b f := by
  rw [← map_toList]; exact TreeMap.forIn_eq_forIn_toList

@[tally_rule] theorem map_minEntry? : (t.map cmp).minEntry? = (t.good cmp).first :=
  (congrArg Impl.Const.minEntry? (inner_map cmp t)).trans (minEntry?_impl _)
@[tally_rule] theorem map_maxEntry? : (t.map cmp).maxEntry? = (t.good cmp).last :=
  (congrArg Impl.Const.maxEntry? (inner_map cmp t)).trans (maxEntry?_impl _)
@[tally_rule] theorem map_minKey? : (t.map cmp).minKey? = (t.good cmp).first.map (·.1) :=
  (congrArg Impl.minKey? (inner_map cmp t)).trans (minKey?_impl _)
@[tally_rule] theorem map_maxKey? : (t.map cmp).maxKey? = (t.good cmp).last.map (·.1) :=
  (congrArg Impl.maxKey? (inner_map cmp t)).trans (maxKey?_impl _)

@[tally_rule] theorem map_insertMany (l : List (α × β)) :
    (t.map cmp).insertMany l = l.foldl (fun m e => m.insert e.1 e.2) (t.map cmp) := by
  induction l generalizing t with
  | nil => exact TreeMap.insertMany_nil
  | cons e l ih => rw [TreeMap.insertMany_cons, List.foldl_cons, map_insert, ih]
@[tally_rule] theorem map_ofList (l : List (α × β)) : TreeMap.ofList l cmp = l.foldl (fun m e => m.insert e.1 e.2) (leaf.map cmp) := by
  rw [← map_insertMany, ← map_emptyColl]; exact TreeMap.ofList_eq_insertMany_empty
omit [TransCmp cmp] in
@[tally_rule] theorem set_insertMany (s : TreeSet α cmp) (l : List α) : s.insertMany l = l.foldl (fun s a => s.insert a) s := by
  induction l generalizing s with
  | nil => exact TreeSet.insertMany_nil
  | cons a l ih => rw [TreeSet.insertMany_cons, List.foldl_cons, ih]
omit [TransCmp cmp] in
@[tally_rule] theorem set_ofList (l : List α) : TreeSet.ofList l cmp = l.foldl (fun s a => s.insert a) ∅ := by
  rw [← set_insertMany]; exact TreeSet.ofList_eq_insertMany_empty
end
end Tally
