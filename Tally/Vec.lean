import Tally.Rules

/-!
# Arrays and strings

`tally` cannot hold an `Array` in registers directly. It holds a size and a binary tree instead, and
`Vec.array` says which array they stand for. The rules below replace operations on arrays by operations on
trees, which take a logarithmic number of steps. Strings are lists of characters.
-/
namespace Tally

/-- A binary tree with a value for every index. The children of index `i` are `2i+1` and `2i+2`. All values
below `leaf d` are `d`. -/
inductive Trie (α : Type) where
  | leaf (d : α)
  | node (l : Trie α) (x : α) (r : Trie α)

variable {α β : Type}

def Trie.get : Trie α → Nat → α
  | leaf d, _ => d
  | node l x r, i => if i = 0 then x else if i % 2 = 1 then l.get (i/2) else r.get (i/2 - 1)

def Trie.left : Trie α → Trie α
  | leaf d => leaf d
  | node l _ _ => l
def Trie.right : Trie α → Trie α
  | leaf d => leaf d
  | node _ _ r => r
def Trie.root : Trie α → α
  | leaf d => d
  | node _ x _ => x

def Trie.set (t : Trie α) (i : Nat) (y : α) : Trie α :=
  if h : i = 0 then .node t.left y t.right
  else if i % 2 = 1 then .node (t.left.set (i/2) y) t.root t.right
  else .node t.left t.root (t.right.set (i/2 - 1) y)
termination_by i
decreasing_by all_goals omega

theorem Trie.get_eq (t : Trie α) (i : Nat) :
    t.get i = if i = 0 then t.root else if i % 2 = 1 then t.left.get (i/2) else t.right.get (i/2 - 1) := by
  cases t with
  | leaf d => simp [get, root, left, right]
  | node l x r => rfl

theorem Trie.get_set (t : Trie α) (i : Nat) (y : α) (j : Nat) : (t.set i y).get j = if j = i then y else t.get j := by
  induction t, i using Trie.set.induct generalizing j with
  | case1 t =>
    rw [set, dite_eq_left rfl, get_eq t j]
    simp only [get]
    split <;> rfl
  | case2 t i h0 h1 ih =>
    rw [set, dite_eq_right h0, ite_eq_left h1, get_eq t j]
    simp only [get, ih]
    by_cases hj : j = 0
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right (by omega)]
    · rw [ite_eq_right hj, ite_eq_right hj]
      by_cases hj1 : j % 2 = 1
      · rw [ite_eq_left hj1, ite_eq_left hj1]
        by_cases e : j = i
        · rw [ite_eq_left e, ite_eq_left (by omega)]
        · rw [ite_eq_right e, ite_eq_right (by omega)]
      · rw [ite_eq_right hj1, ite_eq_right hj1, ite_eq_right (by omega)]
  | case3 t i h0 h1 ih =>
    rw [set, dite_eq_right h0, ite_eq_right h1, get_eq t j]
    simp only [get, ih]
    by_cases hj : j = 0
    · rw [ite_eq_left hj, ite_eq_left hj, ite_eq_right (by omega)]
    · rw [ite_eq_right hj, ite_eq_right hj]
      by_cases hj1 : j % 2 = 1
      · rw [ite_eq_left hj1, ite_eq_left hj1, ite_eq_right (by omega)]
      · rw [ite_eq_right hj1, ite_eq_right hj1]
        by_cases e : j = i
        · rw [ite_eq_left e, ite_eq_left (by omega)]
        · rw [ite_eq_right e, ite_eq_right (by omega)]

/-- how `tally` holds an array -/
structure Vec (α : Type) where
  size : Nat
  tree : Trie α

@[tally_view] def Vec.array (v : Vec α) : Array α := Array.ofFn (n := v.size) fun i => v.tree.get i.val

/-- the elements from index `n - 1` down to 0, in front of `l` -/
def Trie.elems (t : Trie α) : Nat → List α → List α
  | 0, l => l
  | n+1, l => t.elems n (t.get n :: l)
def Vec.list (v : Vec α) : List α := v.tree.elems v.size []

def Vec.push (v : Vec α) (x : α) : Vec α := ⟨v.size + 1, v.tree.set v.size x⟩
def Vec.ofList (v : Vec α) : List α → Vec α
  | [] => v
  | x :: l => (v.push x).ofList l

@[simp] theorem Vec.size_array (v : Vec α) : v.array.size = v.size := by simp [array]
@[simp] theorem Vec.getElem_array (v : Vec α) (i : Nat) (h : i < v.array.size) : v.array[i] = v.tree.get i := by simp [array]
theorem Vec.ext_array {v : Vec α} {a : Array α} (hs : v.size = a.size) (h : ∀ i (h : i < a.size), v.tree.get i = a[i]) : v.array = a :=
  Array.ext (by simp [hs]) fun i h1 h2 => by simp [h i h2]

theorem Trie.elems_eq (t : Trie α) (n : Nat) : ∀ l, t.elems n l = (List.range n).map t.get ++ l := by
  induction n with
  | zero => intro l; simp [elems]
  | succ n ih => intro l; rw [elems, ih, List.range_succ]; simp
theorem Vec.toList_array (v : Vec α) : v.array.toList = v.list := by
  rw [list, Trie.elems_eq, List.append_nil]
  apply List.ext_getElem
  · simp
  · intro i h1 h2; simp
theorem Vec.push_array (v : Vec α) (x : α) : v.array.push x = (v.push x).array := by
  refine (ext_array (by simp [push]) fun i h => ?_).symm
  rw [Array.getElem_push]
  simp only [push, Trie.get_set, size_array, getElem_array]
  simp only [Array.size_push, size_array] at h
  by_cases e : i = v.size
  · rw [ite_eq_left e, dite_eq_right (by omega)]
  · rw [ite_eq_right e, dite_eq_left (by omega)]
theorem Vec.ofList_array (l : List α) : ∀ v : Vec α, (v.ofList l).array = v.array ++ l.toArray := by
  induction l with
  | nil => intro v; simp [ofList]
  | cons x l ih => intro v; rw [ofList, ih, ← push_array]; simp

/-- `tally` takes values apart with this -/
theorem Vec.array.cases (v : Vec α) : v.array = Array.mk v.list := by rw [← toList_array]

/-! ## Rules for arrays -/
section
variable (v w : Vec α) (x : α) (i : Nat) [Inhabited α]

def emptyVec : Vec α := ⟨0, .leaf default⟩
theorem emptyVec_array : (emptyVec : Vec α).array = #[] := by simp [Vec.array, emptyVec]

@[tally_rule] theorem array_mk (l : List α) : Array.mk l = (emptyVec.ofList l).array := by
  rw [Vec.ofList_array, emptyVec_array]; simp
@[tally_rule] theorem array_toArray (l : List α) : l.toArray = (emptyVec.ofList l).array := array_mk l
@[tally_rule] theorem array_empty : (Array.empty : Array α) = emptyVec.array := emptyVec_array.symm
@[tally_rule] theorem array_empty' (n : Nat) : (Array.emptyWithCapacity n : Array α) = emptyVec.array := emptyVec_array.symm
@[tally_rule] theorem array_emptyColl : (EmptyCollection.emptyCollection : Array α) = emptyVec.array := emptyVec_array.symm
omit [Inhabited α] in
@[tally_rule] theorem array_replicate (n : Nat) : Array.replicate n x = (Vec.mk n (.leaf x)).array :=
  (Vec.ext_array (by simp) fun i h => by simp [Trie.get]).symm
omit [Inhabited α] in
@[tally_rule] theorem array_size : v.array.size = v.size := v.size_array
omit [Inhabited α] in
@[tally_rule] theorem array_toList : v.array.toList = v.list := v.toList_array
omit [Inhabited α] in
@[tally_rule] theorem array_push : v.array.push x = (v.push x).array := v.push_array x
omit [Inhabited α] in
@[tally_rule] theorem array_getElem (h : i < v.array.size) : v.array[i]'h = v.tree.get i := v.getElem_array i h
omit [Inhabited α] in
@[tally_rule] theorem array_getInternal (h : i < v.array.size) : v.array.getInternal i h = v.tree.get i := v.getElem_array i h
@[tally_rule] theorem array_getElem! : v.array[i]! = if i < v.size then v.tree.get i else default := by
  by_cases h : i < v.size
  · rw [getElem!_pos _ _ (by simpa using h), ite_eq_left h, v.getElem_array]
  · rw [getElem!_neg _ _ (by simpa using h), ite_eq_right h]
@[tally_rule] theorem array_get! : v.array.get!Internal i = if i < v.size then v.tree.get i else default := array_getElem! v i
omit [Inhabited α] in
@[tally_rule] theorem array_getElem? : v.array[i]? = if i < v.size then some (v.tree.get i) else none := by
  by_cases h : i < v.size
  · rw [ite_eq_left h, Array.getElem?_eq_getElem (by simpa using h), v.getElem_array]
  · rw [ite_eq_right h, Array.getElem?_eq_none (by simpa using h)]
omit [Inhabited α] in
@[tally_rule] theorem array_getD (d : α) : v.array.getD i d = if i < v.size then v.tree.get i else d := by
  rw [Array.getD_eq_getD_getElem?, array_getElem?]; split <;> rfl
omit [Inhabited α] in
theorem set_array (h : i < v.size) : (Vec.mk v.size (v.tree.set i x)).array = v.array.set i x (by simpa using h) := by
  refine Vec.ext_array (by simp) fun j hj => ?_
  rw [Array.getElem_set, Trie.get_set]
  by_cases e : j = i
  · rw [ite_eq_left e, ite_eq_left e.symm]
  · rw [ite_eq_right e, ite_eq_right (Ne.symm e), v.getElem_array]
omit [Inhabited α] in
@[tally_rule] theorem array_set (h : i < v.array.size) : v.array.set i x h = (Vec.mk v.size (v.tree.set i x)).array :=
  (set_array v x i (by simpa using h)).symm
omit [Inhabited α] in
@[tally_rule] theorem array_setIfInBounds :
    v.array.setIfInBounds i x = (Vec.mk v.size (if i < v.size then v.tree.set i x else v.tree)).array := by
  by_cases h : i < v.size
  · rw [ite_eq_left h, set_array v x i h, Array.setIfInBounds, dite_eq_left (by simpa using h)]
  · rw [ite_eq_right h, Array.setIfInBounds, dite_eq_right (by simpa using h)]
omit [Inhabited α] in
@[tally_rule] theorem array_set! :
    v.array.set! i x = (Vec.mk v.size (if i < v.size then v.tree.set i x else v.tree)).array := array_setIfInBounds v x i
omit [Inhabited α] in
@[tally_rule] theorem array_pop : v.array.pop = (Vec.mk (v.size - 1) v.tree).array :=
  (Vec.ext_array (by simp) fun i h => by simp).symm
omit [Inhabited α] in
@[tally_rule] theorem array_isEmpty : v.array.isEmpty = decide (v.size = 0) := by simp [Array.isEmpty]
omit [Inhabited α] in
@[tally_rule] theorem array_append : v.array ++ w.array = (v.ofList w.list).array := by
  rw [Vec.ofList_array, ← Vec.toList_array]
@[tally_rule] theorem array_back! : v.array.back! = v.array[v.size - 1]! := by rw [Array.back!, v.size_array]
omit [Inhabited α] in
@[tally_rule] theorem array_back? : v.array.back? = v.array[v.size - 1]? := by rw [Array.back?, v.size_array]
omit [Inhabited α] in
@[tally_rule] theorem array_eq : (v.array = w.array) = (v.list = w.list) := by
  rw [← Vec.toList_array, ← Vec.toList_array]; exact propext Array.toList_inj.symm
omit [Inhabited α] in
@[tally_rule] theorem array_beq [BEq α] : (v.array == w.array) = (v.list == w.list) := by
  rw [← Vec.toList_array, ← Vec.toList_array, Array.beq_toList]
omit [Inhabited α] in
@[tally_rule] theorem array_map [Inhabited β] (f : α → β) : v.array.map f = (v.list.map f).toArray := by
  rw [← Vec.toList_array, ← Array.toList_map, Array.toArray_toList]
omit [Inhabited α] in
@[tally_rule] theorem array_filter (p : α → Bool) (n : Nat) (h : n = v.size) : v.array.filter p 0 n = (v.list.filter p).toArray := by
  subst h
  rw [← Vec.toList_array, ← Array.toList_filter, Array.toArray_toList, v.size_array]
omit [Inhabited α] in
@[tally_rule] theorem array_filterMap (f : α → Option β) (n : Nat) (h : n = v.size) :
    v.array.filterMap f 0 n = (v.list.filterMap f).toArray := by
  subst h; rw [← Vec.toList_array, ← Array.toList_filterMap, Array.toArray_toList, v.size_array]
omit [Inhabited α] in
@[tally_rule] theorem array_foldl (f : β → α → β) (b : β) (n : Nat) (h : n = v.size) : v.array.foldl f b 0 n = v.list.foldl f b := by
  subst h; rw [← Vec.toList_array, Array.foldl_toList, v.size_array]
omit [Inhabited α] in
@[tally_rule] theorem array_foldr (f : α → β → β) (b : β) (n : Nat) (h : n = v.size) : v.array.foldr f b n 0 = v.list.foldr f b := by
  subst h; rw [← Vec.toList_array, Array.foldr_toList, v.size_array]
omit [Inhabited α] in
@[tally_rule] theorem array_any (p : α → Bool) (n : Nat) (h : n = v.size) : v.array.any p 0 n = v.list.any p := by
  subst h; rw [← Vec.toList_array, Array.any_toList, v.size_array]
omit [Inhabited α] in
@[tally_rule] theorem array_all (p : α → Bool) (n : Nat) (h : n = v.size) : v.array.all p 0 n = v.list.all p := by
  subst h; rw [← Vec.toList_array, Array.all_toList, v.size_array]
omit [Inhabited α] in
@[tally_rule] theorem array_contains [BEq α] : v.array.contains x = v.list.contains x := by
  rw [← Vec.toList_array, Array.contains_toList]
omit [Inhabited α] in
@[tally_rule] theorem array_find? (p : α → Bool) : v.array.find? p = v.list.find? p := by
  rw [← Vec.toList_array, Array.find?_toList]
omit [Inhabited α] in
@[tally_rule] theorem array_sum [Add α] [Zero α] : v.array.sum = v.list.sum := by rw [← Vec.toList_array, Array.sum_toList]
omit [Inhabited α] in
@[tally_rule] theorem array_reverse : v.array.reverse = v.list.reverse.toArray := by
  rw [← Vec.toList_array, ← Array.toList_reverse, Array.toArray_toList]
omit [Inhabited α] in
@[tally_rule] theorem array_extract (i j : Nat) : v.array.extract i j = (v.list.extract i j).toArray := by
  rw [← Vec.toList_array, ← Array.toList_extract, Array.toArray_toList]
omit [Inhabited α] in
@[tally_rule] theorem array_zip (w : Vec β) : v.array.zip w.array = (v.list.zip w.list).toArray := by
  rw [← Vec.toList_array, ← Vec.toList_array, ← Array.toList_zip, Array.toArray_toList]
@[tally_rule] theorem array_range (n : Nat) : Array.range n = (List.range n).toArray := by
  rw [← Array.toList_range, Array.toArray_toList]
omit [Inhabited α] in
theorem array_set' {a : Array α} (w : Vec α) {j : Nat} (y : α) (e : a = w.array) (h : j < a.size) :
    a.set j y h = (Vec.mk w.size (w.tree.set j y)).array := by subst e; exact array_set w y j h
omit [Inhabited α] in
@[tally_rule] theorem array_swap (j : Nat) (hi : i < v.array.size) (hj : j < v.array.size) :
    v.array.swap i j hi hj = (Vec.mk v.size ((v.tree.set i (v.tree.get j)).set j (v.tree.get i))).array := by
  rw [Array.swap_def]
  simp only [Vec.getElem_array]
  exact array_set' ⟨v.size, _⟩ _ (array_set v (v.tree.get j) i hi) _
omit [Inhabited α] in
@[tally_rule] theorem array_swapIfInBounds (j : Nat) : v.array.swapIfInBounds i j =
    if i < v.size then if j < v.size then (Vec.mk v.size ((v.tree.set i (v.tree.get j)).set j (v.tree.get i))).array else v.array else v.array := by
  rw [Array.swapIfInBounds_def]
  by_cases hi : i < v.size
  · by_cases hj : j < v.size
    · rw [ite_eq_left hi, ite_eq_left hj, dite_eq_left (by simpa using hi), dite_eq_left (by simpa using hj), array_swap]
    · rw [ite_eq_left hi, ite_eq_right hj, dite_eq_left (by simpa using hi), dite_eq_right (by simpa using hj)]
  · rw [ite_eq_right hi, dite_eq_right (by simpa using hi)]
omit [Inhabited α] in
@[tally_rule] theorem array_modify (f : α → α) : v.array.modify i f =
    (Vec.mk v.size (if i < v.size then v.tree.set i (f (v.tree.get i)) else v.tree)).array := by
  refine (Vec.ext_array (by simp) fun j hj => ?_).symm
  rw [Array.getElem_modify, v.getElem_array]
  by_cases h : i < v.size
  · rw [ite_eq_left h, Trie.get_set]
    by_cases e : i = j
    · subst e; simp
    · rw [ite_eq_right (Ne.symm e), ite_eq_right e]
  · rw [ite_eq_right h, ite_eq_right (by simp at hj; omega)]
end

/-! ## Loops -/

section
variable {m : Type → Type _} [Monad m]
/-- `for` over a list -/
def forList (f : α → β → m (ForInStep β)) : List α → β → m β
  | [], b => pure b
  | a :: l, b => f a b >>= fun r => match r with
    | .done b => pure b
    | .yield b => forList f l b

@[tally_rule] theorem list_forIn (l : List α) (b : β) (f : α → β → m (ForInStep β)) : forIn l b f = forList f l b := by
  induction l generalizing b with
  | nil => rfl
  | cons a l ih =>
    rw [List.forIn_cons, forList]
    congr 1; funext r
    cases r with
    | done b => rfl
    | yield b => exact ih b
@[tally_rule] theorem array_forIn (v : Vec α) (b : β) (f : α → β → m (ForInStep β)) : forIn v.array b f = forList f v.list b := by
  rw [← list_forIn, ← Vec.toList_array, Array.forIn_toList]
@[tally_rule] theorem range_forIn (a n s : Nat) (h : 0 < s) (b : β) (f : Nat → β → m (ForInStep β)) :
    forIn (Std.Legacy.Range.mk a n s h) b f = forList f (List.range' a ((n - a + s - 1) / s) s) b := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range', list_forIn]; rfl
/-- `for h : x in l`, where `C` is a test that replaces the proof `h` -/
theorem forIn'_test {l l' : List α} (e : l = l') (C : α → Prop) [DecidablePred C] (hC : ∀ a ∈ l, C a) (b : β)
    (f : (a : α) → C a → β → m (ForInStep β)) (g : (a : α) → a ∈ l → β → m (ForInStep β)) (hg : ∀ a h b, g a h b = f a (hC a h) b) :
    forIn' l b g = forList (fun a b => if h : C a then f a h b else pure (.yield b)) l' b := by
  subst e
  rw [← list_forIn]
  refine Eq.trans ?_ (rfl : forIn' l b (fun a _ b => if h : C a then f a h b else pure (.yield b)) = _)
  congr 1; funext a h b
  rw [hg, dite_eq_left (hC a h)]
@[tally_rule] theorem range_forIn' (a n s : Nat) (h : 0 < s) (b : β) (f : (i : Nat) → i ∈ Std.Legacy.Range.mk a n s h → β → m (ForInStep β)) :
    forIn' (Std.Legacy.Range.mk a n s h) b f =
      forList (fun i b => if h : a ≤ i ∧ i < n ∧ (i - a) % s = 0 then f i h b else pure (.yield b)) (List.range' a ((n - a + s - 1) / s) s) b :=
  (Std.Legacy.Range.forIn'_eq_forIn'_range' ..).trans
    (forIn'_test rfl (fun i => a ≤ i ∧ i < n ∧ (i - a) % s = 0) (fun _ h => Std.Legacy.Range.mem_of_mem_range' h) b _ _ fun _ _ _ => rfl)
end

/-! `a...b` and the other ranges of numbers -/

theorem rco_list (a b : Nat) : (a...b).toList = List.range' a (b - a) := by
  by_cases h : a ≤ b
  · have e := List.range'_eq_toList_rco (m := a) (n := b - a)
    rw [Nat.add_sub_cancel' h] at e; exact e.symm
  · rw [Nat.toList_rco_eq_nil (by omega), Nat.sub_eq_zero_of_le (by omega)]; rfl

open Lean in
/-- rules for ranges with the constructor `mk`, from the list `l` of its elements -/
macro "range_rules" n:ident xs:ident* " : " r:term:max l:term:max test:term:max " by " eq:term : command => do
  let nm (s : String) := mkIdent (n.getId.appendAfter s)
  let toList := mkIdent (`Std ++ n.getId ++ `forIn'_eq_forIn'_toList)
  let mem := mkIdent (`Std ++ n.getId ++ `mem_toList_iff_mem)
  let memIff := mkIdent (`Std ++ n.getId ++ `mem_iff)
  `(@[tally_rule] theorem $(nm "_toList") ($xs* : Nat) : ($r).toList = $l := $eq
    @[tally_rule] theorem $(nm "_forIn") {m : Type → Type _} [Monad m] [LawfulMonad m] {β : Type} ($xs* : Nat) (b : β)
        (f : Nat → β → m (ForInStep β)) : forIn $r b f = forList f $l b := by
      rw [← list_forIn, ← $(nm "_toList"):ident $xs*]
      exact ($toList (f := fun a _ => f a)).trans rfl
    @[tally_rule] theorem $(nm "_forIn'") {m : Type → Type _} [Monad m] [LawfulMonad m] {β : Type} ($xs* : Nat) (b : β)
        (f : (i : Nat) → i ∈ $r → β → m (ForInStep β)) :
        forIn' (d := inferInstance) $r b f = forList (fun i b => if h : $test i then f i (Iff.mpr $memIff h) b else pure (.yield b)) $l b :=
      Eq.trans $toList (forIn'_test ($(nm "_toList"):ident $xs*) $test (fun _ h => Iff.mp $memIff (Iff.mp $mem h)) b _ _ fun _ _ _ => rfl))

range_rules Rco x y : (Std.Rco.mk x y) (List.range' x (y - x)) (fun i => x ≤ i ∧ i < y) by rco_list x y
range_rules Rcc x y : (Std.Rcc.mk x y) (List.range' x (y + 1 - x)) (fun i => x ≤ i ∧ i ≤ y) by Nat.toList_rcc_eq_toList_rco.trans (rco_list x (y + 1))
range_rules Roo x y : (Std.Roo.mk x y) (List.range' (x + 1) (y - (x + 1))) (fun i => x < i ∧ i < y) by Nat.toList_roo_eq_toList_rco.trans (rco_list (x + 1) y)
range_rules Roc x y : (Std.Roc.mk x y) (List.range' (x + 1) (y + 1 - (x + 1))) (fun i => x < i ∧ i ≤ y) by Nat.toList_roc_eq_toList_rco.trans (rco_list (x + 1) (y + 1))
range_rules Rio y : (Std.Rio.mk y) (List.range' 0 (y - 0)) (fun i => i < y) by Nat.toList_rio_eq_toList_rco.trans (rco_list 0 y)
range_rules Ric y : (Std.Ric.mk y) (List.range' 0 (y + 1 - 0)) (fun i => i ≤ y) by Nat.toList_ric_eq_toList_rco.trans (rco_list 0 (y + 1))

/-! ## Equations for library functions -/

@[tally_eqn] theorem mergeSort_eqn (l : List α) (le : α → α → Bool) : l.mergeSort le =
    match l with
    | [] => []
    | [a] => [a]
    | a :: b :: l' => List.merge ((List.take ((l'.length + 3)/2) (a :: b :: l')).mergeSort le) ((List.drop ((l'.length + 3)/2) (a :: b :: l')).mergeSort le) le := by
  match l with
  | [] => simp
  | [a] => simp
  | a :: b :: l' => rw [List.mergeSort]; simp

@[tally_rule] theorem list_getElem [Inhabited α] (l : List α) (i : Nat) (h : i < l.length) : l[i] = l.getD i default := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h]; rfl

/-! ## Rules for strings -/

attribute [tally_view] String.ofList
@[tally_rule] theorem string_eq (l m : List Char) : (String.ofList l = String.ofList m) = (l = m) := propext String.ofList_inj
/-- the order of strings -/
def charsLt : List Char → List Char → Bool
  | _, [] => false
  | [], _ :: _ => true
  | a :: l, b :: m => a < b || (a == b && charsLt l m)
theorem charsLt_iff (l m : List Char) : charsLt l m = true ↔ l < m := by
  induction l generalizing m with
  | nil => cases m <;> simp [charsLt]
  | cons a l ih => cases m with
    | nil => simp [charsLt]
    | cons b m => simp [charsLt, List.cons_lt_cons_iff, ih]
@[tally_rule] theorem string_lt (l m : List Char) : (String.ofList l < String.ofList m) = (charsLt l m = true) := by
  rw [charsLt_iff]; exact propext (by rw [← String.toList_lt_toList_iff]; simp)
@[tally_rule] theorem string_le (l m : List Char) : (String.ofList l ≤ String.ofList m) = ¬ (charsLt m l = true) := by
  rw [charsLt_iff]; exact propext (by rw [← Std.not_lt, ← String.toList_lt_toList_iff]; simp)
@[tally_rule] theorem string_compare (l m : List Char) : (String.ofList l).compare (String.ofList m) =
    if charsLt l m then .lt else if l = m then .eq else .gt := by
  have h : ∀ s t : String, s.compare t = if s < t then .lt else if s = t then .eq else .gt := by
    intro s t
    show compare s t = _
    split <;> rename_i h1
    · exact Std.compare_eq_lt.mpr h1
    split <;> rename_i h2
    · exact Std.compare_eq_iff_eq.mpr h2
    · cases e : compare s t with
      | lt => exact absurd (Std.compare_eq_lt.mp e) h1
      | eq => exact absurd (Std.compare_eq_iff_eq.mp e) h2
      | gt => rfl
  rw [h]
  simp only [string_lt, String.ofList_inj]
@[tally_rule] theorem string_beq (l m : List Char) : (String.ofList l == String.ofList m) = (l == m) := by
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, String.ofList_inj]
@[tally_rule] theorem string_toList (l : List Char) : (String.ofList l).toList = l := String.toList_ofList
@[tally_rule] theorem string_length (l : List Char) : (String.ofList l).length = l.length := String.length_ofList
@[tally_rule] theorem string_append (l m : List Char) : String.ofList l ++ String.ofList m = String.ofList (l ++ m) := String.ofList_append.symm
@[tally_rule] theorem string_append' (l m : List Char) : (String.ofList l).append (String.ofList m) = String.ofList (l ++ m) := String.ofList_append.symm
@[tally_rule] theorem string_push (l : List Char) (c : Char) : (String.ofList l).push c = String.ofList (l ++ [c]) := by
  rw [← String.toList_inj]; simp
@[tally_rule] theorem string_isEmpty (l : List Char) : (String.ofList l).isEmpty = l.isEmpty := by
  rw [Bool.eq_iff_iff, String.isEmpty_iff, List.isEmpty_iff, ← String.ofList_nil, String.ofList_inj]

end Tally
