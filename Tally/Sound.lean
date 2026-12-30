import Tally.Prim
import Tally.Force

/-!
# What an accepted run proves

* `trace_sound`: a loop, checked as a chain of states.
* `facts_sound`: tables of facts `f args = result`, where every row may use earlier rows.
* `heap_sound`: tables of cells, which represent values of recursive types.
* `Valid.gather`, `Valid.append`: new tables from old ones.
-/
namespace Tally

variable {v n : Nat} {α : Type}

theorem shift_eq (n : Nat) : 1 <<< ((v+1)*n) = 2^((v+1)*n) := Nat.one_shiftLeft _

theorem pack_of_lt {X : Nat} (h : X < 2^((v+1)*n)) : X = pack v (lane v X) n := by
  rw [pack_lane, Nat.mod_eq_of_lt h]

theorem lane_ge {X t : Nat} (h : X < 2^((v+1)*n)) (ht : n ≤ t) : lane v X t = 0 := by
  rw [lane, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ ht))), Nat.zero_mod]

/-! ## Loops -/

/-- Checks `n` steps from `s0` to `s1`. `Rs`: one packed column per register, with `n+1` rows. -/
def traceCheck (H : List Hint) (v : Nat) (T : Code α) (tabs : List (List Nat)) (Rs s0 s1 : List Nat) (n : Nat) : Bool :=
  share (1 <<< ((v+1)*n)) fun wn =>   -- not `2^((v+1)*n)`: the kernel's size guard overestimates powers
  share ((wn - 1) / (2^(v+1) - 1)) fun o => share (o * 2^v) fun h =>
  shareMap (fun R => R % wn) Rs fun Ps => shareMap (fun R => (R >>> (v+1)) % wn) Rs fun Ss =>
  Nat.beq s0.length Rs.length && (Nat.beq s1.length Rs.length &&
  (allB Rs.length (fun i => Nat.beq (Ps.getD i 0 &&& h) 0) &&
  (allB Rs.length (fun i => Nat.beq (Rs.getD i 0 % 2^(v+1)) (s0.getD i 0)) &&
  (allB Rs.length (fun i => Nat.beq (Rs.getD i 0 / wn % 2^(v+1)) (s1.getD i 0)) &&
  T.check H v o h wn 0 (tabs.map fun X => (false, X)) Ss Ps o))))

theorem good_rows {Xs : List Nat} (hr : ∀ i, i < Xs.length → pack v (lane v (Xs.getD i 0)) n &&& pack v (fun _ => 2^v) n = 0)
    {P : List Nat} (hP : ∀ i, P.getD i 0 = pack v (lane v (Xs.getD i 0)) n) :
    Good v n (row v Xs) (pack v (fun _ => 1) n) (pack v (fun _ => 1) n * 2^v) P := by
  refine ⟨rfl, by rw [Nat.mul_comm, pack_const], fun i => ?_, fun i t ht => ?_⟩
  · rw [hP]; exact pack_congr fun t _ => (row_getD Xs t i).symm
  · rw [row_getD]
    by_cases hi : i < Xs.length
    · exact lt_of_mask (fun t _ => lane_lt _ t) (hr i hi) t ht
    · rw [getD_of_le (by omega), lane_zero_left]; exact half_pos v

theorem tabs_untimed (tabs : List (List Nat)) (k : Nat) :
    (tabs.map fun X => (false, X)).getD k (false, []) = (false, tabs.getD k []) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases tabs[k]? <;> rfl

/-- An accepted trace leads from `s0` to `s1`, for every `F` that satisfies the code equation `hF`. -/
theorem trace_sound {F : Env → α} (T : Code α) (Φ : Nat → List Nat → Prop) (r : Nat)
    (hF : allN r fun s => ∀ x, T.vc Φ (fun s' => F s' = x) (fun y => y = x) (F s = x) s)
    (tabs : List (List Nat)) (hT : ∀ k, Valid v (Φ k) (tabs.getD k []))
    (H : List Hint) (Rs s0 s1 : List Nat) (n : Nat) (hr : Nat.beq Rs.length r = true)
    (Hc : traceCheck H v T tabs Rs s0 s1 n = true) : F s0 = F s1 := by
  simp only [traceCheck, share_eq, shareMap_eq, Bool.and_eq_true, Nat.beq_eq, allB_iff, shift_eq, ones_eq] at Hc
  obtain ⟨hlen, hlen1, hrange, hinit, hlast, hcheck⟩ := Hc
  rw [Nat.beq_eq] at hr
  have hh : pack v (fun _ => 1) n * 2^v = pack v (fun _ => 2^v) n := by rw [Nat.mul_comm, pack_const]
  have hP : ∀ i, (Rs.map (fun R => R % 2^((v+1)*n))).getD i 0 = pack v (lane v (Rs.getD i 0)) n := fun i => by
    rw [getD_map (f := fun R => R % 2^((v+1)*n)) (Nat.zero_mod _), pack_lane]
  have G := good_rows (n := n) (fun i hi => by have := hrange i hi; rwa [hP, hh] at this) hP
  have hS : ∀ i, (Rs.map (fun R => (R >>> (v+1)) % 2^((v+1)*n))).getD i 0 = pack v (fun t => (row v Rs (t+1)).getD i 0) n := fun i => by
    rw [getD_map (f := fun R => (R >>> (v+1)) % 2^((v+1)*n)) (by simp), ← pack_lane, Nat.shiftRight_eq_div_pow]
    exact pack_congr fun t _ => by rw [lane_div, row_getD]
  have step : ∀ t, t < n → F (row v Rs t) = F (row v Rs (t+1)) := by
    intro t ht
    refine T.vc_sound (allN_elim hF (by rw [row_length, hr]) _) ?_
    refine T.check_sound (ν := fun t => row v Rs (t+1)) (τ := fun _ => 0) hS (fun t => by rw [row_length, List.length_map])
      (fun t i => by rw [row_getD]; exact lane_lt _ _) (pack_zero n).symm (fun _ _ => half_pos v) Φ _ _ G (fun _ => 1)
      (fun _ _ => Nat.le_refl 1) hcheck t ht rfl rfl fun k j h0 _ => ?_
    rw [tabs_untimed] at h0 ⊢
    exact hT k j h0
  have run : ∀ t, t ≤ n → F (row v Rs 0) = F (row v Rs t) := by
    intro t; induction t with
    | zero => exact fun _ => rfl
    | succ t ih => exact fun ht => (ih (by omega)).trans (step t (by omega))
  have h0 : row v Rs 0 = s0 := ext_getD (by rw [row_length, hlen]) fun i hi => by
    rw [row_length] at hi; rw [row_getD, lane_zero]; exact hinit i hi
  have hl : row v Rs n = s1 := ext_getD (by rw [row_length, hlen1]) fun i hi => by
    rw [row_length] at hi; rw [row_getD]; exact hlast i hi
  rw [← h0, run n (Nat.le_refl n), hl]

/-- row `j` of a table, for the kernel, whose powers are limited -/
def rowS (v : Nat) (Xs : List Nat) (j : Nat) : List Nat := Xs.map fun X => (X >>> ((v+1)*j)) % 2^(v+1)
theorem rowS_eq (Xs : List Nat) (j : Nat) : rowS v Xs j = row v Xs j :=
  List.map_congr_left fun X _ => by rw [Nat.shiftRight_eq_div_pow, lane]

/-- The result of a loop at a state that does not continue. `js` lists the rows that the lookups on the way
use. Checks that fail give `none`. -/
def Code.outV (v : Nat) (tabs : List (List Nat)) : Code α → List Nat → Env → Option α
  | .leaf _, _, _ => none
  | .out g, _, s => some (g s)
  | .letE e a, js, s => share (e.eval s) fun x => a.outV v tabs js (x :: s)
  | .ite c a b, js, s => bif Nat.beq (c.eval s % 2) 1 then a.outV v tabs js s else b.outV v tabs js s
  | .gate _ a, js, s => a.outV v tabs js s
  | .same y z a, js, s => bif Nat.beq (y.eval s) (z.eval s) then a.outV v tabs js s else none
  | .assert c a, js, s => bif Nat.beq (c.eval s % 2) 1 then a.outV v tabs js s else none
  | .site _ _ _ _, [], _ => none
  | .site t len _ a, j :: js, s =>
      (fun r => bif Nat.beq r.length len && Nat.blt 0 (r.getD 0 0) then a.outV v tabs js (r ++ s) else none) (rowS v (tabs.getD t []) j)

theorem bif_some {β : Type} {b : Bool} {o : Option β} {x : β} (h : (bif b then o else none) = some x) : b = true ∧ o = some x := by
  cases b with
  | false => cases h
  | true => exact ⟨rfl, h⟩

theorem Code.outV_sound {tabs : List (List Nat)} {Φ : Nat → List Nat → Prop} {K : List Nat → Prop}
    (hT : ∀ k, Valid v (Φ k) (tabs.getD k [])) (x : α) (a : Code α) :
    ∀ (js : List Nat) (s : Env), a.outV v tabs js s = some x → a.wp Φ K (fun y => y = x) s := by
  induction a with
  | leaf es => intro js s H; cases js <;> cases H
  | out g => intro js s H; cases js <;> exact Option.some.inj H
  | letE e a ih =>
    intro js s H
    refine ⟨_, rfl, ih js _ ?_⟩
    have H : share (e.eval s) (fun x => a.outV v tabs js (x :: s)) = some x := by cases js <;> exact H
    rwa [share_eq] at H
  | ite c a b iha ihb =>
    intro js s H
    have H : (bif Nat.beq (c.eval s % 2) 1 then a.outV v tabs js s else b.outV v tabs js s) = some x := by cases js <;> exact H
    refine ⟨fun h => iha js s ?_, fun h => ihb js s ?_⟩
    · rwa [h] at H
    · rwa [show Nat.beq (c.eval s % 2) 1 = false from Bool.eq_false_iff.mpr fun e => h (Nat.eq_of_beq_eq_true e)] at H
  | gate i a ih => intro js s H; refine ih js s ?_; cases js <;> exact H
  | same y z a ih =>
    intro js s H
    have H : (bif Nat.beq (y.eval s) (z.eval s) then a.outV v tabs js s else none) = some x := by cases js <;> exact H
    exact ⟨Nat.eq_of_beq_eq_true (bif_some H).1, ih js s (bif_some H).2⟩
  | assert c a ih =>
    intro js s H
    have H : (bif Nat.beq (c.eval s % 2) 1 then a.outV v tabs js s else none) = some x := by cases js <;> exact H
    exact ⟨Nat.eq_of_beq_eq_true (bif_some H).1, ih js s (bif_some H).2⟩
  | site t len i a ih =>
    intro js s H
    cases js with
    | nil => cases H
    | cons j js =>
      have H := bif_some H
      rw [rowS_eq, Bool.and_eq_true, Nat.beq_eq, Nat.blt_eq, row_getD] at H
      have := exN_intro (P := fun ys => Φ t ys ∧ a.wp Φ K (fun y => y = x) (ys ++ s)) ⟨hT t j (by omega), ih js _ H.2⟩
      rwa [H.1.1] at this

/-- the value of `F` at a state where it does not loop -/
theorem result_sound {F : Env → α} (T : Code α) (Φ : Nat → List Nat → Prop) (r : Nat)
    (hF : allN r fun s => ∀ x, T.vc Φ (fun s' => F s' = x) (fun y => y = x) (F s = x) s)
    (tabs : List (List Nat)) (hT : ∀ k, Valid v (Φ k) (tabs.getD k []))
    (js : List Nat) (s : List Nat) (x : α) (hr : Nat.beq s.length r = true) (H : T.outV v tabs js s = some x) : F s = x :=
  T.vc_sound (allN_elim hF (Nat.beq_eq.mp hr) x) (T.outV_sound hT x js s H)

/-- a goal whose code ends with `()` -/
theorem goal_sound {P : Prop} (T : Code Unit) (Φ : Nat → List Nat → Prop)
    (h : T.vc Φ (fun _ => True) (fun y => y = ()) P []) (tabs : List (List Nat)) (hT : ∀ k, Valid v (Φ k) (tabs.getD k []))
    (js : List Nat) (H : T.outV v tabs js [] = some ()) : P :=
  T.vc_sound h (T.outV_sound hT () js [] H)

/-! ## Tables of facts -/

/-- The rows for one function. The columns hold the time, the arguments, and the results; `lead` of them come
before the results. `imp` are the columns of earlier rows, proved before, that this block may also use. -/
structure Block where
  body : Code Unit
  lead : Nat
  n : Nat
  cols : List Nat
  imp : List Nat
  hints : List Hint

/-- own rows, followed by imported rows -/
def joinCols (v n : Nat) (Xs Ys : List Nat) : List Nat := List.zipWith (fun X Y => X ^^^ (Y <<< ((v+1)*n))) Xs Ys

def Block.check (v : Nat) (tabs : List (Bool × List Nat)) (b : Block) : Bool :=
  share (1 <<< ((v+1)*b.n)) fun wn => share ((wn - 1) / (2^(v+1) - 1)) fun o => share (o * 2^v) fun h =>
  Nat.beq b.imp.length b.cols.length && (allB b.cols.length (fun i => Nat.blt (b.cols.getD i 0) wn) &&
  (allB b.cols.length (fun i => Nat.beq (b.cols.getD i 0 &&& h) 0) &&
  b.body.check b.hints v o h wn (b.cols.getD 0 0) tabs (b.cols.drop b.lead) b.cols o))

def factsCheck (v : Nat) (bs : List Block) (ext : List (List Nat)) : Bool :=
  (fun tabs => bs.all (·.check v tabs))
    (bs.map (fun b => (true, joinCols v b.n b.cols b.imp)) ++ ext.map fun X => (false, X))

/-- `P` for every element, together with its position -/
def Each {β : Type} (P : Nat → β → Prop) : Nat → List β → Prop
  | _, [] => True
  | k, b :: bs => P k b ∧ Each P (k+1) bs

theorem Each.get {β : Type} {P : Nat → β → Prop} : ∀ {bs : List β} {i : Nat}, Each P i bs → ∀ {k : Nat} {b : β}, bs[k]? = some b → P (i+k) b := by
  intro bs
  induction bs with
  | nil => intro i _ k b hk; simp at hk
  | cons a bs ih =>
    intro i h k b hk
    cases k with
    | zero => simp at hk; exact hk ▸ h.1
    | succ k => simp at hk; have := ih h.2 hk; rwa [show i + (k+1) = i + 1 + k by omega]

theorem getD_zipWith {f : Nat → Nat → Nat} (h0 : f 0 0 = 0) {Xs Ys : List Nat} (hl : Ys.length = Xs.length) (i : Nat) :
    (List.zipWith f Xs Ys).getD i 0 = f (Xs.getD i 0) (Ys.getD i 0) := by
  by_cases hi : i < Xs.length
  · rw [List.getD_eq_getElem?_getD, List.getElem?_zipWith, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
      List.getElem?_eq_getElem hi, List.getElem?_eq_getElem (hl ▸ hi)]; rfl
  · rw [getD_of_le (by rw [List.length_zipWith]; omega), getD_of_le (by omega), getD_of_le (by omega), h0]

theorem joinCols_getD {Xs Ys : List Nat} (hl : Ys.length = Xs.length) (i : Nat) :
    (joinCols v n Xs Ys).getD i 0 = Xs.getD i 0 ^^^ (Ys.getD i 0 <<< ((v+1)*n)) :=
  getD_zipWith (f := fun X Y => X ^^^ (Y <<< ((v+1)*n))) (by simp) hl i

/-- every row of `joinCols` comes from one of the two tables -/
theorem joinCols_row {Xs Ys : List Nat} (hl : Ys.length = Xs.length) (hX : ∀ i, i < Xs.length → Xs.getD i 0 < 2^((v+1)*n)) (j : Nat) :
    row v (joinCols v n Xs Ys) j = if j < n then row v Xs j else row v Ys (j-n) := by
  have hlen : (joinCols v n Xs Ys).length = Xs.length := by rw [joinCols, List.length_zipWith]; omega
  split
  · rename_i hj
    refine ext_getD (by rw [row_length, row_length, hlen]) fun i _ => ?_
    rw [row_getD, row_getD, joinCols_getD hl, lane_xor, lane_shl, ite_eq_left hj, Nat.xor_zero]
  · rename_i hj
    refine ext_getD (by rw [row_length, row_length, hlen, hl]) fun i hi => ?_
    rw [row_length, hlen] at hi
    rw [row_getD, row_getD, joinCols_getD hl, lane_xor, lane_shl, ite_eq_right hj, lane_ge (hX i hi) (by omega), Nat.zero_xor]

theorem row_zero (Xs : List Nat) (j : Nat) : lane v (Xs.getD 0 0) j = (row v Xs j).getD 0 0 := (row_getD Xs j 0).symm

theorem tab_getD (l : List (Bool × List Nat)) (k : Nat) : l.getD k (false, []) = l[k]?.getD (false, []) :=
  List.getD_eq_getElem?_getD

/-- In an accepted set of blocks, every row states a fact. `hb` says that the body of block `k` justifies `Φ k`. -/
theorem facts_sound (Φ : Nat → List Nat → Prop) (bs : List Block) (ext : List (List Nat))
    (hb : Each (fun k b => allN b.cols.length fun r => b.body.vc Φ (fun es => es = r.drop b.lead) (fun _ => True) (Φ k r) r) 0 bs)
    (hI : Each (fun k b => Valid v (Φ k) b.imp) 0 bs) (hE : Each (fun k X => Valid v (Φ k) X) bs.length ext)
    (Hc : factsCheck v bs ext = true) : Each (fun k b => Valid v (Φ k) b.cols) 0 bs := by
  rw [factsCheck, List.all_eq_true] at Hc
  have hblock : ∀ {k : Nat} {b : Block}, bs[k]? = some b → b.imp.length = b.cols.length ∧ (∀ i, i < b.cols.length → b.cols.getD i 0 < 2^((v+1)*b.n)) := by
    intro k b hk
    have H := Hc b (List.mem_of_getElem? hk)
    simp only [Block.check, share_eq, Bool.and_eq_true, Nat.beq_eq, allB_iff, Nat.blt_eq, shift_eq] at H
    exact ⟨H.1, H.2.1⟩
  -- rows of blocks, by induction on their time
  have main : ∀ (T k : Nat) (b : Block), bs[k]? = some b → ∀ t, t < b.n → lane v (b.cols.getD 0 0) t = T → Φ k (row v b.cols t) := by
    intro T
    induction T using Nat.strongRecOn with
    | ind T ih =>
    intro k b hk t ht hT
    have H := Hc b (List.mem_of_getElem? hk)
    simp only [Block.check, share_eq, Bool.and_eq_true, Nat.beq_eq, allB_iff, Nat.blt_eq, shift_eq, ones_eq] at H
    obtain ⟨hl, hlt, hrange, hcheck⟩ := H
    have hh : pack v (fun _ => 1) b.n * 2^v = pack v (fun _ => 2^v) b.n := by rw [Nat.mul_comm, pack_const]
    have hP : ∀ i, b.cols.getD i 0 = pack v (lane v (b.cols.getD i 0)) b.n := fun i => by
      by_cases hi : i < b.cols.length
      · exact pack_of_lt (hlt i hi)
      · rw [getD_of_le (by omega), pack_congr (fun t _ => lane_zero_left t), pack_zero]
    have G := good_rows (n := b.n) (fun i hi => by have := hrange i hi; rwa [hP, hh] at this) hP
    have hb := Each.get hb hk
    rw [Nat.zero_add] at hb
    have hvc := allN_elim hb (row_length (v := v) b.cols t)
    refine b.body.vc_sound hvc ?_
    have hdrop : ∀ t i, ((row v b.cols t).drop b.lead).getD i 0 = lane v ((b.cols.drop b.lead).getD i 0) t := fun t i => by
      rw [row, ← List.map_drop]; exact row_getD _ _ _
    refine b.body.check_sound (ν := fun t => (row v b.cols t).drop b.lead) (τ := lane v (b.cols.getD 0 0)) (fun i => ?_)
      (fun t => by rw [List.length_drop, List.length_drop, row_length]) (fun t i => by rw [hdrop]; exact lane_lt _ _)
      (hP 0) (fun t ht => by have := G.bnd 0 t ht; rwa [row_getD] at this) Φ _ _ G (fun _ => 1) (fun _ _ => Nat.le_refl 1)
      hcheck t ht rfl rfl fun k' j h0 htime => ?_
    · rw [pack_congr (fun t _ => hdrop t i), List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]; exact hP _
    · rw [tab_getD] at h0 htime ⊢
      by_cases hk' : k' < bs.length
      · obtain ⟨b', hb'⟩ : ∃ b', bs[k']? = some b' := ⟨_, List.getElem?_eq_getElem hk'⟩
        have e : ((bs.map (fun b => (true, joinCols v b.n b.cols b.imp)) ++ ext.map fun X => (false, X))[k']?.getD (false, []))
            = (true, joinCols v b'.n b'.cols b'.imp) := by
          rw [List.getElem?_append_left (by rw [List.length_map]; exact hk'), List.getElem?_map, hb']; rfl
        rw [e] at h0 htime ⊢
        obtain ⟨hl', hlt'⟩ := hblock hb'
        have htime := htime rfl
        simp only [row_zero] at h0 htime ⊢
        rw [joinCols_row hl' hlt'] at h0 htime ⊢
        split
        · rename_i hj
          simp only [hj, ite_true] at h0 htime
          exact ih _ (by rw [← hT]; simpa only [row_getD] using htime) k' b' hb' j hj (row_zero _ _)
        · rename_i hj
          simp only [hj, ite_false] at h0
          have := Each.get hI hb'
          rw [Nat.zero_add] at this
          exact this _ (by rwa [row_zero])
      · by_cases hk2 : k' - bs.length < ext.length
        · obtain ⟨X, hX⟩ : ∃ X, ext[k' - bs.length]? = some X := ⟨_, List.getElem?_eq_getElem hk2⟩
          have e : ((bs.map (fun b => (true, joinCols v b.n b.cols b.imp)) ++ ext.map fun X => (false, X))[k']?.getD (false, []))
              = (false, X) := by
            rw [List.getElem?_append_right (by rw [List.length_map]; omega), List.length_map, List.getElem?_map, hX]; rfl
          rw [e] at h0 ⊢
          have := Each.get hE hX
          rw [show bs.length + (k' - bs.length) = k' by omega] at this
          exact this j h0
        · rw [List.getElem?_eq_none (by simp only [List.length_append, List.length_map]; omega)] at h0
          exact absurd (lane_zero_left j) h0
  have : ∀ {bs' : List Block} {i : Nat}, (∀ k b, bs'[k]? = some b → bs[i+k]? = some b) → Each (fun k b => Valid v (Φ k) b.cols) i bs' := by
    intro bs'
    induction bs' with
    | nil => intro i _; trivial
    | cons b bs' ih =>
      intro i h
      have hk := h 0 b rfl
      refine ⟨fun j h0 => ?_, ih fun k c hc => by have := h (k+1) c (by simpa using hc); rwa [show i + 1 + k = i + (k+1) by omega]⟩
      obtain ⟨_, hlt⟩ := hblock hk
      by_cases hj : j < b.n
      · exact main _ i b hk j hj rfl
      · refine absurd ?_ h0
        by_cases h0 : 0 < b.cols.length
        · exact lane_ge (hlt 0 h0) (by omega)
        · rw [getD_of_le (by omega), lane_zero_left]
  exact this fun k b h => by rwa [Nat.zero_add]

/-! ## Tables made from other tables -/

def eqCols : List Nat → List Nat → Bool
  | [], [] => true
  | X :: Xs, Y :: Ys => Nat.beq X Y && eqCols Xs Ys
  | _, _ => false

theorem eqCols_eq : ∀ {Xs Ys : List Nat}, eqCols Xs Ys = true → Xs = Ys := by
  intro Xs
  induction Xs with
  | nil => intro Ys H; cases Ys with | nil => rfl | cons => cases H
  | cons X Xs ih =>
    intro Ys H
    cases Ys with
    | nil => cases H
    | cons Y Ys => rw [eqCols, Bool.and_eq_true, Nat.beq_eq] at H; rw [H.1, ih H.2]

/-- `Zs` consists of `n` rows that `net` fetches from `Xs`, using `m` lanes on the way -/
def gatherCheck (v m n : Nat) (net : Net) (Xs Zs : List Nat) : Bool :=
  share (1 <<< ((v+1)*n)) fun wn => Net.route v ((1 <<< ((v+1)*m) - 1) / (2^(v+1) - 1)) net Xs fun Ys =>
    Nat.beq Ys.length Xs.length && eqCols (Ys.map fun Y => Y % wn) Zs

theorem Valid.gather {φ : List Nat → Prop} {Xs : List Nat} (h : Valid v φ Xs) (m n : Nat) (net : Net) (Zs : List Nat)
    (H : gatherCheck v m n net Xs Zs = true) : Valid v φ Zs := by
  rw [gatherCheck, share_eq, shift_eq, shift_eq, ones_eq] at H
  obtain ⟨Ys, H, hY⟩ := Net.route_sound net Xs H
  rw [Bool.and_eq_true, Nat.beq_eq] at H
  obtain ⟨hl, H⟩ := H
  rw [← eqCols_eq H]
  have e : ∀ i j, lane v ((Ys.map fun Y => Y % 2^((v+1)*n)).getD i 0) j = if j < n then lane v (Ys.getD i 0) j else 0 := fun i j => by
    rw [getD_map (f := fun Y => Y % 2^((v+1)*n)) (Nat.zero_mod _), ← pack_lane, lane_pack (fun _ _ => lane_lt _ _)]
  intro j h0
  rw [e] at h0
  split at h0
  · rename_i hj
    rcases hY j with hz | ⟨j', hj'⟩
    · exact absurd (hz 0) h0
    · have : row v (Ys.map fun Y => Y % 2^((v+1)*n)) j = row v Xs j' :=
        ext_getD (by rw [row_length, List.length_map, row_length, hl]) fun i _ => by
          rw [row_getD, row_getD, e, ite_eq_left hj]; exact hj' i
      rw [this]
      exact h j' (by rw [← show _ = _ from hj' 0]; exact h0)
  · exact absurd rfl h0

theorem Valid.append {φ : List Nat → Prop} {Xs Ys : List Nat} (hX : Valid v φ Xs) (hY : Valid v φ Ys) (n : Nat)
    (H : (Nat.beq Ys.length Xs.length && allB Xs.length fun i => Nat.blt (Xs.getD i 0) (1 <<< ((v+1)*n))) = true) :
    Valid v φ (joinCols v n Xs Ys) := by
  rw [Bool.and_eq_true, Nat.beq_eq, allB_iff] at H
  obtain ⟨hl, hlt⟩ := H
  intro j h0
  rw [row_zero] at h0
  rw [joinCols_row hl (fun i hi => by have := hlt i hi; rwa [Nat.blt_eq, shift_eq] at this)] at h0 ⊢
  by_cases hj : j < n
  · rw [ite_eq_left hj] at h0 ⊢; exact hX j (by rwa [row_zero])
  · rw [ite_eq_right hj] at h0 ⊢; exact hY _ (by rwa [row_zero])

theorem Valid.empty {φ : List Nat → Prop} (Xs : List Nat) (h : Nat.beq (Xs.getD 0 0) 0 = true) : Valid v φ Xs := by
  intro j h0
  rw [Nat.beq_eq.mp h, lane_zero_left] at h0; exact absurd rfl h0

theorem Valid.take {φ ψ : List Nat → Prop} {Xs : List Nat} (h : Valid v φ Xs) (k : Nat) (hk : Nat.blt 0 k = true) (hi : allN Xs.length fun r => φ r → ψ (r.take k)) :
    Valid v ψ (Xs.take k) := by
  intro j h0
  have e : row v (Xs.take k) j = (row v Xs j).take k := List.map_take
  rw [e]
  have : (Xs.take k).getD 0 0 = Xs.getD 0 0 := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_take, List.getD_eq_getElem?_getD, ite_eq_left (Nat.blt_eq.mp hk)]
  exact allN_elim hi (row_length _ _) (h j (by rwa [this] at h0))

theorem Each.nil {β : Type} (P : Nat → β → Prop) (k : Nat) : Each P k [] := trivial
theorem Each.cons {β : Type} (P : Nat → β → Prop) (k : Nat) (b : β) (bs : List β) (h : P k b) (t : Each P (k+1) bs) : Each P k (b :: bs) := ⟨h, t⟩
theorem Each.head {β : Type} {P : Nat → β → Prop} {k : Nat} {b : β} {bs : List β} (h : Each P k (b :: bs)) : P k b := h.1
theorem Each.tail {β : Type} {P : Nat → β → Prop} {k : Nat} {b : β} {bs : List β} (h : Each P k (b :: bs)) : Each P (k+1) bs := h.2

/-- a table with one row -/
theorem Valid.single {φ : List Nat → Prop} (r : List Nat) (hr : r.all (fun x => Nat.blt x (2^(v+1))) = true) (h : φ r) : Valid v φ r := by
  have e : row v r 0 = r := by
    refine ext_getD (row_length _ _) fun i hi => ?_
    rw [row_length] at hi
    rw [row_getD, lane_zero]
    have := List.all_eq_true.mp hr (r.getD i 0) (by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; exact List.getElem_mem hi)
    exact Nat.mod_eq_of_lt (Nat.blt_eq.mp this)
  intro j h0
  by_cases hj : j = 0
  · subst hj; rwa [e]
  · refine absurd ?_ h0
    have hlt : r.getD 0 0 < 2^((v+1)*1) := by
      rw [Nat.mul_one]
      cases r with
      | nil => exact Nat.two_pow_pos _
      | cons x xs => exact Nat.blt_eq.mp (List.all_eq_true.mp hr x List.mem_cons_self)
    exact lane_ge hlt (by omega)

/-- the value of a table given as a list of tables -/
theorem Each.table {Φ : Nat → List Nat → Prop} : ∀ {tabs : List (List Nat)} {i : Nat}, Each (fun k X => Valid v (Φ k) X) i tabs →
    ∀ k, Valid v (Φ (i+k)) (tabs.getD k []) := by
  intro tabs i h k
  rw [List.getD_eq_getElem?_getD]
  cases e : tabs[k]? with
  | none => intro j h0; exact absurd (lane_zero_left j) h0
  | some X => exact h.get e

theorem Each.tables {Φ : Nat → List Nat → Prop} {tabs : List (List Nat)} (h : Each (fun k X => Valid v (Φ k) X) 0 tabs) (k : Nat) :
    Valid v (Φ k) (tabs.getD k []) := by
  have := h.table k; rwa [Nat.zero_add] at this

/-! ## Heaps -/

section heap
variable {D : Type}

/-- The value of code `c`, which may refer to the values of smaller codes. `R c` is the cell. -/
noncomputable def heapDec (mk : (Nat → D) → Nat → List Nat → D) (d0 : D) (R : Nat → List Nat) : Nat → D :=
  WellFounded.fix (r := (· < ·)) Nat.lt_wfRel.wf fun c rec => mk (fun q => if h : q < c then rec q h else d0) c (R c)

theorem heapDec_eq (mk : (Nat → D) → Nat → List Nat → D) (d0 : D) (R : Nat → List Nat) (c : Nat) :
    heapDec mk d0 R c = mk (fun q => if q < c then heapDec mk d0 R q else d0) c (R c) := by
  rw [heapDec, WellFounded.fix_eq]
  congr 1

/-- `heapDec` for evaluation in the kernel -/
noncomputable def heapEval (mk : (Nat → D) → Nat → List Nat → D) (d0 : D) (R : Nat → List Nat) (fuel : Nat) : Nat → D :=
  Nat.rec (motive := fun _ => Nat → D) (fun _ => d0) (fun _ ih c => mk (fun q => if q < c then ih q else d0) c (R c)) fuel

theorem heapEval_eq (mk : (Nat → D) → Nat → List Nat → D) (d0 : D) (R : Nat → List Nat) (fuel : Nat) :
    ∀ c, c < fuel → heapDec mk d0 R c = heapEval mk d0 R fuel c := by
  induction fuel with
  | zero => intro c h; omega
  | succ f ih =>
    intro c h
    rw [heapDec_eq]
    show _ = mk (fun q => if q < c then heapEval mk d0 R f q else d0) c (R c)
    congr 1; funext q
    split
    · exact ih q (by omega)
    · rfl

/-- The cell with code `c`: the code first, then the fields. The low `b` bits of a code are the tag; the
rest is the position in the table, counted from 1, or 0 for a value without fields. -/
def cell (v b : Nat) (Xs : List Nat) (c : Nat) : List Nat :=
  if c / 2^b = 0 then [c] else row v Xs (c / 2^b - 1)

/-- Checks that the codes match the positions, and that every cell satisfies `body`. -/
def heapCheck (v n b : Nat) (Xs : List Nat) (body : Code Unit) : Bool :=
  share (1 <<< ((v+1)*n)) fun wn => share ((wn - 1) / (2^(v+1) - 1)) fun o => share (o * 2^v) fun h =>
  Nat.blt n (2^(v+1)) && (allB Xs.length (fun i => Nat.blt (Xs.getD i 0) wn) && (allB Xs.length (fun i => Nat.beq (Xs.getD i 0 &&& h) 0) &&
  ((Exp.divPow (.reg 0) b).peval [] v o h Xs (fun J => Nat.beq (J <<< (v+1) + o) (J + n <<< ((v+1)*n))) &&
  body.check [] v o h wn 0 [] [] Xs o)))

theorem pack_index (n : Nat) : ∀ c, 2^(v+1) * pack v (fun j => j + 1 + c) n + pack v (fun _ => 1) n + c
    = pack v (fun j => j + 1 + c) n + (n + c) * 2^((v+1)*n) := by
  induction n with
  | zero => intro c; simp [pack]
  | succ n ih =>
    intro c
    have := ih (c+1)
    rw [pack, pack, pack_congr (fun t _ => show t + 1 + 1 + c = t + 1 + (c+1) by omega), Nat.mul_succ, Nat.pow_add 2 ((v+1)*n)]
    generalize pack v (fun j => j + 1 + (c+1)) n = p at *
    generalize pack v (fun _ => 1) n = q at *
    generalize 2^((v+1)*n) = Z at *
    generalize 2^(v+1) = W at *
    have h2 := congrArg (W * ·) this
    simp only [Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_comm Z W, Nat.mul_left_comm n W Z, Nat.mul_left_comm c W Z, Nat.mul_comm W c] at h2 ⊢
    omega

theorem index_unique {J : Nat} (H : J <<< (v+1) + pack v (fun _ => 1) n = J + n <<< ((v+1)*n)) : J = pack v (fun j => j + 1) n := by
  have h := pack_index (v := v) n 0
  simp only [Nat.add_zero] at h
  rw [Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.mul_comm] at H
  have hW := one_lt_width (v := v)
  generalize pack v (fun j => j + 1) n = p at *
  generalize pack v (fun _ => 1) n = q at *
  generalize 2^((v+1)*n) = Z at *
  obtain ⟨k, hk⟩ : ∃ k, 2^(v+1) = k + 1 + 1 := ⟨2^(v+1) - 2, by omega⟩
  rw [hk] at h H
  generalize n * Z = z at *
  have : (k+1) * J = (k+1) * p := by
    rw [Nat.succ_mul (k+1)] at h H; omega
  exact Nat.eq_of_mul_eq_mul_left (by omega) this

/-- Every cell of an accepted table decodes to `mk` of its fields. -/
theorem heap_sound (mk : (Nat → D) → Nat → List Nat → D) (d0 : D) (φ : List Nat → Prop) (n b : Nat) (Xs : List Nat) (body : Code Unit)
    (hb : allN Xs.length fun r => body.vc (fun _ _ => False) (fun _ => True) (fun _ => True) (
      heapDec mk d0 (cell v b Xs) (r.getD 0 0) = mk (fun q => if q < r.getD 0 0 then heapDec mk d0 (cell v b Xs) q else d0) (r.getD 0 0) r → φ r) r)
    (H : heapCheck v n b Xs body = true) : Valid v φ Xs := by
  simp only [heapCheck, share_eq, Bool.and_eq_true, Nat.beq_eq, allB_iff, Nat.blt_eq, shift_eq, ones_eq] at H
  obtain ⟨hn, hlt, hrange, hindex, hcheck⟩ := H
  have hh : pack v (fun _ => 1) n * 2^v = pack v (fun _ => 2^v) n := by rw [Nat.mul_comm, pack_const]
  have hP : ∀ i, Xs.getD i 0 = pack v (lane v (Xs.getD i 0)) n := fun i => by
    by_cases hi : i < Xs.length
    · exact pack_of_lt (hlt i hi)
    · rw [getD_of_le (by omega), pack_congr (fun t _ => lane_zero_left t), pack_zero]
  have G := good_rows (n := n) (fun i hi => by have := hrange i hi; rwa [hP, hh] at this) hP
  obtain ⟨hJb, hJ⟩ := (Exp.divPow (.reg 0) b).peval_sound G _ hindex
  rw [Nat.beq_eq] at hJ
  have hJ := index_unique hJ
  intro j h0
  have h00 : 0 < Xs.length := by
    rcases Nat.eq_zero_or_pos Xs.length with h | h
    · exact absurd (by rw [getD_of_le (by omega), lane_zero_left]) h0
    · exact h
  have hj : j < n := by
    rcases Nat.lt_or_ge j n with h | h
    · exact h
    · exact absurd (lane_ge (hlt 0 h00) h) h0
  -- the codes are at the right positions
  have hcode : lane v (Xs.getD 0 0) j / 2^b = j + 1 := by
    have e1 : lane v _ j = lane v _ j := congrArg (lane v · j) hJ
    rw [lane_pack (fun t ht => lt_width (hJb t ht)), ite_eq_left hj, Exp.eval, Exp.eval, row_getD] at e1
    rwa [lane_pack (fun t ht => by omega), ite_eq_left hj] at e1
  have hvc := allN_elim hb (row_length (v := v) Xs j)
  refine body.vc_sound hvc ?_ ?_
  · refine body.check_sound (ν := fun _ => []) (τ := fun _ => 0) (S := []) (fun i => ?_) (fun _ => rfl) (fun t i => half_pos _)
      (pack_zero n).symm (fun _ _ => half_pos v) _ _ _ G (fun _ => 1) (fun _ _ => Nat.le_refl 1) hcheck j hj rfl trivial
      fun k j h0 => ?_
    · exact (pack_zero n).symm
    · exact absurd (lane_zero_left j) h0
  · rw [row_getD]
    rw [heapDec_eq]
    congr 1
    rw [cell, hcode, ite_eq_right (by omega), Nat.add_sub_cancel]

/-- values without fields need no cell -/
theorem heap_nullary (mk : (Nat → D) → Nat → List Nat → D) (d0 : D) (v b : Nat) (Xs : List Nat) (t : Nat) (ht : t + 1 ≤ 2^b) :
    heapDec (fun rec c r => mk rec (c % 2^b) r) d0 (cell v b Xs) t
      = mk (cut d0 (heapDec (fun rec c r => mk rec (c % 2^b) r) d0 (cell v b Xs)) t) t [t] := by
  rw [heapDec_eq, cell, ite_eq_left (Nat.div_eq_of_lt ht), Nat.mod_eq_of_lt ht]; rfl

/-- `row` for evaluation in the kernel, with shifts instead of divisions. The position is computed once. -/
noncomputable def rowRun (m : Nat) (Xs : List Nat) (s : Nat) : List Nat := forceN s fun s => Xs.map fun X => forceN ((X >>> s) &&& m) fun y => y

/-- `heapDec (cell …)` for evaluation in the kernel: every code is computed before it is used -/
noncomputable def heapRun (mk : (Nat → D) → Nat → List Nat → D) (d0 : D) (v b : Nat) (Xs : List Nat) (fuel : Nat) : Nat → D :=
  Nat.rec (motive := fun _ => Nat → D) (fun _ => d0)
    (fun _ ih c => mk (fun q => forceN q fun q => iteB (Nat.blt q c) (ih q) d0) c
      (iteB (Nat.beq (c >>> b) 0) [c] (rowRun (2^(v+1) - 1) Xs ((v+1) * (c >>> b - 1))))) fuel

/-- for literals in the program: the kernel evaluates the left-hand side -/
theorem heap_literal (mk : (Nat → D) → Nat → List Nat → D) (d0 : D) (v b : Nat) (Xs : List Nat) (fuel : Nat) :
    ∀ c, c < fuel → heapRun mk d0 v b Xs fuel c = heapDec mk d0 (cell v b Xs) c := by
  have hr (j : Nat) : rowRun (2^(v+1) - 1) Xs ((v+1) * j) = row v Xs j := by
    simp only [rowRun, row, forceN_eq]
    refine List.map_congr_left fun X _ => ?_
    rw [Nat.and_two_pow_sub_one_eq_mod, Nat.shiftRight_eq_div_pow, lane]
  induction fuel with
  | zero => intro c h; omega
  | succ f ih =>
    intro c h
    rw [heapDec_eq]
    show mk (fun q => forceN q fun q => iteB (Nat.blt q c) (heapRun mk d0 v b Xs f q) d0) c _ = _
    congr 1
    · funext q
      rw [forceN_eq, Nat.blt, iteB_lt]
      split
      · exact ih q (by omega)
      · rfl
    · rw [iteB_eq, hr, cell, Nat.shiftRight_eq_div_pow]

end heap
end Tally
