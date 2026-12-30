import Tally.Net

/-!
# Programs, and checking all rows of a run together

`Code` describes the body of a function whose arguments are held in registers. `Code.wp` is its meaning, as
a predicate: a caller knows only that some row of a table justifies each result it uses. `Code.check` checks
all rows of an execution together, on packed columns, and `Code.check_sound` relates the two.
-/
namespace Tally

inductive Code (α : Type) where
  /-- the new state of a loop, or the results of a function -/
  | leaf (es : List Exp)
  /-- the result of a loop. Only the last state needs it, so it can be any function of the state. -/
  | out (g : Env → α)
  /-- puts a value in a new register -/
  | letE (e : Exp) (a : Code α)
  /-- `a` if `c` is odd, else `b` -/
  | ite (c : Exp) (a b : Code α)
  /-- `a`. The hint decides whether it is checked with all registers set to 0 in the rows that do not
  reach it, so that values which are never computed cannot overflow. -/
  | gate (i : Nat) (a : Code α)
  /-- requires `x = y` -/
  | same (x y : Exp) (a : Code α)
  /-- requires that `c` is odd -/
  | assert (c : Exp) (a : Code α)
  /-- puts some row of table `t`, which has `len` columns, in new registers. The hint says which one. -/
  | site (t len i : Nat) (a : Code α)

/-- `∃ y₁ … yₙ, P [y₁, …, yₙ]` -/
def exN : Nat → (List Nat → Prop) → Prop
  | 0, P => P []
  | n+1, P => ∃ y, exN n fun ys => P (y :: ys)

theorem exN_intro {ys : List Nat} : ∀ {P : List Nat → Prop}, P ys → exN ys.length P := by
  induction ys with
  | nil => exact fun h => h
  | cons y ys ih => exact fun h => ⟨y, ih h⟩

/-- `∀ x₁ … xₙ, P [x₁, …, xₙ]` -/
def allN : Nat → (List Nat → Prop) → Prop
  | 0, P => P []
  | n+1, P => ∀ x, allN n fun xs => P (x :: xs)

theorem allN_elim {xs : List Nat} : ∀ {P : List Nat → Prop} {n : Nat}, allN n P → xs.length = n → P xs := by
  induction xs with
  | nil => intro P n h hn; subst hn; exact h
  | cons x xs ih => intro P n h hn; subst hn; exact ih (h x) rfl

variable {α : Type}

/-- `Φ t` is what is known about the rows of table `t`; `K` is about the leaf, and `Q` about the result. -/
def Code.wp (Φ : Nat → List Nat → Prop) (K : List Nat → Prop) (Q : α → Prop) : Code α → Env → Prop
  | .leaf es, s => K (es.map (·.eval s))
  | .out g, s => Q (g s)
  | .letE e a, s => ∃ x, x = e.eval s ∧ a.wp Φ K Q (x :: s)
  | .ite c a b, s => (c.eval s % 2 = 1 → a.wp Φ K Q s) ∧ (¬ c.eval s % 2 = 1 → b.wp Φ K Q s)
  | .gate _ a, s => a.wp Φ K Q s
  | .same x y a, s => x.eval s = y.eval s ∧ a.wp Φ K Q s
  | .assert c a, s => c.eval s % 2 = 1 ∧ a.wp Φ K Q s
  | .site t len _ a, s => exN len fun ys => Φ t ys ∧ a.wp Φ K Q (ys ++ s)

/-- `wp → G`, spelled out so that proofs are easy to generate -/
def Code.vc (Φ : Nat → List Nat → Prop) (K : List Nat → Prop) (Q : α → Prop) (G : Prop) : Code α → Env → Prop
  | .leaf es, s => K (es.map (·.eval s)) → G
  | .out g, s => Q (g s) → G
  | .letE e a, s => ∀ x, x = e.eval s → a.vc Φ K Q G (x :: s)
  | .ite c a b, s => (c.eval s % 2 = 1 → a.vc Φ K Q G s) ∧ (¬ c.eval s % 2 = 1 → b.vc Φ K Q G s)
  | .gate _ a, s => a.vc Φ K Q G s
  | .same x y a, s => x.eval s = y.eval s → a.vc Φ K Q G s
  | .assert c a, s => c.eval s % 2 = 1 → a.vc Φ K Q G s
  | .site t len _ a, s => allN len fun ys => Φ t ys → a.vc Φ K Q G (ys ++ s)

theorem exN_elim : ∀ {n : Nat} {P : List Nat → Prop}, exN n P → ∃ ys, ys.length = n ∧ P ys := by
  intro n
  induction n with
  | zero => exact fun h => ⟨[], rfl, h⟩
  | succ n ih => intro P ⟨y, h⟩; obtain ⟨ys, hl, h⟩ := ih h; exact ⟨y :: ys, by rw [List.length_cons, hl], h⟩

theorem Code.vc_sound {Φ : Nat → List Nat → Prop} {K : List Nat → Prop} {Q : α → Prop} {G : Prop} (a : Code α) :
    ∀ {s : Env}, a.vc Φ K Q G s → a.wp Φ K Q s → G := by
  induction a with
  | leaf | out => exact fun h w => h w
  | letE e a ih => intro s h ⟨x, hx, w⟩; exact ih (h x hx) w
  | ite c a b iha ihb =>
    intro s h w
    by_cases hc : c.eval s % 2 = 1
    · exact iha (h.1 hc) (w.1 hc)
    · exact ihb (h.2 hc) (w.2 hc)
  | gate i a ih => exact fun h w => ih h w
  | same x y a ih => exact fun h w => ih (h w.1) w.2
  | assert c a ih => exact fun h w => ih (h w.1) w.2
  | site t len i a ih =>
    intro s h w
    obtain ⟨ys, hl, hΦ, w⟩ := exN_elim w
    exact ih (allN_elim h hl hΦ) w

theorem allN_mono {n : Nat} : ∀ {P R : List Nat → Prop}, (∀ s, P s → R s) → allN n P → allN n R := by
  induction n with
  | zero => exact fun h p => h _ p
  | succ n ih => exact fun h p x => ih (fun s => h (x :: s)) (p x)

/-! ## The packed checker -/

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && allB n p

/-- `y₀ ≥ 1` in the rows marked by `m`, and also `y₀ < τ` if `timed` -/
def rowOk (v o h τ m : Nat) (timed : Bool) (Y : Nat) : Bool :=
  Nat.beq (m &&& (((Y + h - o) &&& h) >>> v)) m &&
    match timed with
    | false => true
    | true => Nat.beq (m &&& (((τ + h - (Y + o)) &&& h) >>> v)) m

/-- `m` marks, with 0/1 lanes, the rows that reach this part. `wn` is `2^((v+1)*n)`. `τ` holds the time of
each row: a row may use only earlier rows of a table that is marked `true`. `S` is what a leaf has to produce. -/
def Code.check (H : List Hint) (v o h wn τ : Nat) (tabs : List (Bool × List Nat)) (S : List Nat) :
    Code α → List Nat → Nat → Bool
  | .leaf es, P, m => Nat.beq es.length S.length && share (m * (2^(v+1) - 1)) fun M =>
      allB S.length fun i => (es.getD i (.const 0)).peval H v o h P fun x => Nat.beq (x &&& M) (S.getD i 0 &&& M)
  | .out _, _, m => Nat.beq m 0
  | .letE e a, P, m => e.peval H v o h P fun x => a.check H v o h wn τ tabs S (x :: P) m
  | .ite c a b, P, m => c.peval H v o h P fun x => share (m &&& x) fun m1 => share (m - m1) fun m2 =>
      a.check H v o h wn τ tabs S P m1 && b.check H v o h wn τ tabs S P m2
  | .gate i a, P, m => match H.getD i (.gate false) with
    | .gate true => share (m * (2^(v+1) - 1)) fun M => shareMap (fun X => X &&& M) P fun P => a.check H v o h wn τ tabs S P m
    | _ => a.check H v o h wn τ tabs S P m
  | .same x y a, P, m => x.peval H v o h P fun x => y.peval H v o h P fun y =>
      Nat.beq ((x ^^^ y) &&& (m * (2^(v+1) - 1))) 0 && a.check H v o h wn τ tabs S P m
  | .assert c a, P, m => c.peval H v o h P fun x => Nat.beq (m &&& x) m && a.check H v o h wn τ tabs S P m
  | .site t len i a, P, m => match H.getD i (.gate false) with
    | .net lanes net => (Nat.beq (tabs.getD t (false, [])).2.length len && Nat.ble 1 len) &&
        Net.route v ((1 <<< ((v+1)*lanes) - 1) / (2^(v+1) - 1)) net (tabs.getD t (false, [])).2 fun Ys => Nat.beq Ys.length len &&
        shareMap (fun Y => Y % wn) Ys fun Ys => allB len (fun i => Nat.beq (Ys.getD i 0 &&& h) 0) &&
        (rowOk v o h τ m (tabs.getD t (false, [])).1 (Ys.getD 0 0) && a.check H v o h wn τ tabs S (Ys ++ P) m)
    | _ => false

/-! ## Soundness -/

theorem allB_iff {n : Nat} {p : Nat → Bool} : allB n p = true ↔ ∀ i, i < n → p i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    rw [allB, Bool.and_eq_true, ih]
    constructor
    · intro ⟨h1, h2⟩ i hi
      by_cases e : i = n
      · exact e ▸ h1
      · exact h2 i (by omega)
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

theorem getD_append (A B : List Nat) (i : Nat) :
    (A ++ B).getD i 0 = if i < A.length then A.getD i 0 else B.getD (i - A.length) 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append]; split <;> rfl

theorem ext_getD {A B : List Nat} (hl : A.length = B.length) (h : ∀ i, i < A.length → A.getD i 0 = B.getD i 0) : A = B :=
  List.ext_getElem hl fun i h1 h2 => by
    have := h i h1
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2, Option.getD_some] using this

theorem getD_of_le {A : List Nat} {i : Nat} (h : A.length ≤ i) : A.getD i 0 = 0 := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]; rfl

/-- row `j` of a table -/
def row (v : Nat) (Xs : List Nat) (j : Nat) : List Nat := Xs.map fun X => lane v X j

variable {v n : Nat}

theorem row_getD (Xs : List Nat) (j i : Nat) : (row v Xs j).getD i 0 = lane v (Xs.getD i 0) j :=
  getD_map (f := fun X => lane v X j) (lane_zero_left j) Xs i
theorem row_length (Xs : List Nat) (j : Nat) : (row v Xs j).length = Xs.length := List.length_map _

/-- Every row of the table satisfies `φ`. The first column is 0 in rows that do not count. -/
def Valid (v : Nat) (φ : List Nat → Prop) (Xs : List Nat) : Prop :=
  ∀ j, lane v (Xs.getD 0 0) j ≠ 0 → φ (row v Xs j)

theorem marked {μ : Nat → Nat} {p : Nat → Prop} [DecidablePred p] (hμ : ∀ t, t < n → μ t ≤ 1)
    (H : pack v μ n &&& pack v (fun t => if p t then 1 else 0) n = pack v μ n) {t : Nat} (ht : t < n) (h1 : μ t = 1) : p t := by
  have hs : ∀ t, t < n → μ t < 2^(v+1) := fun t ht => Nat.lt_of_le_of_lt (hμ t ht) one_lt_width
  rw [pack_and hs (fun _ _ => bit_lt)] at H
  have := pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_left (hs t ht)) hs H t ht
  rw [h1] at this
  by_cases h : p t
  · exact h
  · simp [h] at this

theorem rowOk_sound {o h : Nat} {τ μ f : Nat → Nat} {timed : Bool} (ho : o = pack v (fun _ => 1) n) (hh : h = pack v (fun _ => 2^v) n)
    (hτ : ∀ t, t < n → τ t < 2^v) (hμ : ∀ t, t < n → μ t ≤ 1) (hf : ∀ t, t < n → f t < 2^v)
    (H : rowOk v o h (pack v τ n) (pack v μ n) timed (pack v f n) = true) :
    ∀ t, t < n → μ t = 1 → 1 ≤ f t ∧ (timed = true → f t < τ t) := by
  intro t ht h1
  have hp := half_pos v
  unfold rowOk at H
  rw [Bool.and_eq_true, Nat.beq_eq, ho, hh, pack_le hf (fun _ _ => hp)] at H
  refine ⟨marked hμ H.1 ht h1, fun hT => ?_⟩
  have H := H.2
  rw [hT] at H
  simp only [Nat.beq_eq] at H
  rw [pack_add f, pack_le (g := fun t => f t + 1) hτ (fun t ht => hf t ht)] at H
  exact marked (p := fun t => f t + 1 ≤ τ t) hμ H ht h1

theorem gate_env {ρ : Nat → Env} {o h : Nat} {P : List Nat} (G : Good v n ρ o h P) {μ : Nat → Nat} (hμ : ∀ t, t < n → μ t ≤ 1) :
    Good v n (fun t => (ρ t).map fun x => x &&& (2^(v+1) - 1) * μ t) o h (P.map fun X => X &&& pack v (fun t => (2^(v+1) - 1) * μ t) n)
    ∧ ∀ t, t < n → μ t = 1 → ((ρ t).map fun x => x &&& (2^(v+1) - 1) * μ t) = ρ t := by
  have hM : ∀ t, t < n → (2^(v+1) - 1) * μ t < 2^(v+1) := fun t ht => by
    have := hμ t ht; have := mask_lt (v := v) (μ t); rwa [Nat.mod_eq_of_lt (by omega)] at this
  refine ⟨⟨G.ones, G.half, fun i => ?_, fun i t ht => ?_⟩, fun t ht h1 => ?_⟩
  · rw [getD_map (f := fun X => X &&& pack v (fun t => (2^(v+1) - 1) * μ t) n) (Nat.zero_and _), G.regs,
      pack_and (fun t ht => lt_width (G.bnd i t ht)) hM]
    exact pack_congr fun t _ => (getD_map (f := fun x => x &&& (2^(v+1) - 1) * μ t) (Nat.zero_and _) _ _).symm
  · rw [getD_map (f := fun x => x &&& (2^(v+1) - 1) * μ t) (Nat.zero_and _)]
    exact Nat.lt_of_le_of_lt Nat.and_le_left (G.bnd i t ht)
  · refine ext_getD (List.length_map _) fun i _ => ?_
    rw [getD_map (f := fun x => x &&& (2^(v+1) - 1) * μ t) (Nat.zero_and _), h1, Nat.mul_one, and_full (lt_width (G.bnd i t ht))]

theorem Code.check_sound {H : List Hint} {o h τc : Nat} {tabs : List (Bool × List Nat)} {S : List Nat} {τ : Nat → Nat}
    {ν : Nat → List Nat} (hS : ∀ i, S.getD i 0 = pack v (fun t => (ν t).getD i 0) n) (hSl : ∀ t, (ν t).length = S.length)
    (hSb : ∀ t i, (ν t).getD i 0 < 2^(v+1)) (hτ : τc = pack v τ n) (hτb : ∀ t, t < n → τ t < 2^v)
    (Φ : Nat → List Nat → Prop) (K : List Nat → Prop) (Q : α → Prop) (a : Code α) :
    ∀ {ρ : Nat → Env} {P : List Nat}, Good v n ρ o h P → ∀ (μ : Nat → Nat), (∀ t, t < n → μ t ≤ 1) →
      a.check H v o h (2^((v+1)*n)) τc tabs S P (pack v μ n) = true → ∀ t, t < n → μ t = 1 → K (ν t) →
      (∀ k j, lane v ((tabs.getD k (false, [])).2.getD 0 0) j ≠ 0 →
        ((tabs.getD k (false, [])).1 = true → lane v ((tabs.getD k (false, [])).2.getD 0 0) j < τ t) →
        Φ k (row v (tabs.getD k (false, [])).2 j)) →
      a.wp Φ K Q (ρ t) := by
  have hs : ∀ {μ : Nat → Nat}, (∀ t, t < n → μ t ≤ 1) → ∀ t, t < n → μ t < 2^(v+1) :=
    fun hμ t ht => Nat.lt_of_le_of_lt (hμ t ht) one_lt_width
  have hM : ∀ {μ : Nat → Nat}, (∀ t, t < n → μ t ≤ 1) → ∀ t, t < n → (2^(v+1) - 1) * μ t < 2^(v+1) := @fun μ hμ t ht => by
    have := hμ t ht; have := mask_lt (v := v) (μ t); rwa [Nat.mod_eq_of_lt (by omega)] at this
  induction a with
  | leaf es =>
    intro ρ P G μ hμ H t ht h1 hK _
    rw [check, Bool.and_eq_true, Nat.beq_eq, share_eq, Nat.mul_comm, pack_mul, allB_iff] at H
    obtain ⟨hl, H⟩ := H
    have : es.map (·.eval (ρ t)) = ν t := by
      refine ext_getD (by rw [List.length_map, hSl, hl]) fun i hi => ?_
      rw [List.length_map] at hi
      obtain ⟨hb, H⟩ := (es.getD i (.const 0)).peval_sound G _ (H i (hl ▸ hi))
      rw [Nat.beq_eq, hS, pack_and (fun t ht => lt_width (hb t ht)) (hM hμ), pack_and (fun t _ => hSb t i) (hM hμ)] at H
      have := pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_right (hM hμ t ht))
        (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_right (hM hμ t ht)) H t ht
      rw [h1, Nat.mul_one, and_full (lt_width (hb t ht)), and_full (hSb t i)] at this
      rw [← this, List.getD_eq_getElem?_getD, List.getElem?_map, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
    rw [wp, this]; exact hK
  | out g =>
    intro ρ P G μ hμ H t ht h1 _ _
    rw [check, Nat.beq_eq, ← pack_zero (v := v) n] at H
    have := pack_inj (hs hμ) (fun _ _ => half_pos _) H t ht
    omega
  | letE e a ih =>
    intro ρ P G μ hμ H t ht h1 hK hΦ
    rw [check] at H
    obtain ⟨hb, H⟩ := e.peval_sound G _ H
    refine ⟨_, rfl, ih (ρ := fun t => e.eval (ρ t) :: ρ t) ⟨G.ones, G.half, fun i => ?_, fun i t ht => ?_⟩ μ hμ H t ht h1 hK hΦ⟩
    · cases i with
      | zero => rfl
      | succ i => exact G.regs i
    · cases i with
      | zero => exact hb t ht
      | succ i => exact G.bnd i t ht
  | ite c a b iha ihb =>
    intro ρ P G μ hμ H t ht h1 hK hΦ
    rw [check] at H
    obtain ⟨hc, H⟩ := c.peval_sound G _ H
    have e1 : ∀ t, t < n → μ t &&& c.eval (ρ t) ≤ μ t := fun t _ => Nat.and_le_left
    rw [share_eq, share_eq, Bool.and_eq_true, pack_and (hs hμ) (fun t ht => lt_width (hc t ht)), pack_sub e1] at H
    have ha := iha G _ (fun t ht => Nat.le_trans (e1 t ht) (hμ t ht)) H.1 t ht
    have hb := ihb G _ (fun t ht => Nat.le_trans (Nat.sub_le ..) (hμ t ht)) H.2 t ht
    have e : 1 &&& c.eval (ρ t) = c.eval (ρ t) % 2 := by rw [Nat.and_comm, Nat.and_one_is_mod]
    simp only [h1, e] at ha hb
    exact ⟨fun h => ha h hK hΦ, fun h => hb (by omega) hK hΦ⟩
  | gate i a ih =>
    intro ρ P G μ hμ H t ht h1 hK hΦ
    rw [check] at H
    rw [wp]
    split at H
    · rw [share_eq, shareMap_eq, Nat.mul_comm (pack v μ n), pack_mul] at H
      obtain ⟨G', e⟩ := gate_env G hμ
      have := ih G' μ hμ H t ht h1 hK hΦ
      rwa [e t ht h1] at this
    · exact ih G μ hμ H t ht h1 hK hΦ
  | same x y a ih =>
    intro ρ P G μ hμ H t ht h1 hK hΦ
    rw [check] at H
    obtain ⟨hx, H⟩ := x.peval_sound G _ H
    obtain ⟨hy, H⟩ := y.peval_sound G _ H
    have hxy : ∀ t, t < n → x.eval (ρ t) ^^^ y.eval (ρ t) < 2^(v+1) :=
      fun t ht => Nat.xor_lt_two_pow (lt_width (hx t ht)) (lt_width (hy t ht))
    rw [Bool.and_eq_true, Nat.beq_eq, Nat.mul_comm, pack_mul, pack_xor (fun t ht => lt_width (hx t ht)) (fun t ht => lt_width (hy t ht)),
      pack_and hxy (hM hμ), ← pack_zero (v := v) n] at H
    have := pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_left (hxy t ht)) (fun _ _ => half_pos _) H.1 t ht
    rw [h1, Nat.mul_one, and_full (hxy t ht), xor_eq_zero] at this
    exact ⟨this, ih G μ hμ H.2 t ht h1 hK hΦ⟩
  | assert c a ih =>
    intro ρ P G μ hμ H t ht h1 hK hΦ
    rw [check] at H
    obtain ⟨hc, H⟩ := c.peval_sound G _ H
    rw [Bool.and_eq_true, Nat.beq_eq, pack_and (hs hμ) (fun t ht => lt_width (hc t ht))] at H
    have := pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_left (hs hμ t ht)) (hs hμ) H.1 t ht
    rw [h1, Nat.and_comm, Nat.and_one_is_mod] at this
    exact ⟨this, ih G μ hμ H.2 t ht h1 hK hΦ⟩
  | site k len i a ih =>
    intro ρ P G μ hμ H t ht h1 hK hΦ
    rw [check] at H
    split at H
    · rename_i lanes net _
      rw [Bool.and_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq, Nat.one_shiftLeft, ones_eq] at H
      obtain ⟨⟨hl, hl1⟩, H⟩ := H
      obtain ⟨Ys, H, hY⟩ := Net.route_sound net _ H
      rw [Bool.and_eq_true, Nat.beq_eq, shareMap_eq, Bool.and_eq_true, allB_iff, Bool.and_eq_true] at H
      obtain ⟨hYl, hr, hok, H⟩ := H
      have eY : ∀ i, (Ys.map fun Y => Y % 2^((v+1)*n)).getD i 0 = pack v (lane v (Ys.getD i 0)) n := fun i => by
        rw [getD_map (f := fun Y => Y % 2^((v+1)*n)) (Nat.zero_mod _), pack_lane]
      have hYb : ∀ i t, t < n → lane v (Ys.getD i 0) t < 2^v := by
        intro i t ht
        by_cases hi : i < len
        · have := hr i hi
          rw [Nat.beq_eq, eY, G.half] at this
          exact lt_of_mask (fun t _ => lane_lt _ t) this t ht
        · rw [getD_of_le (by omega), lane_zero_left]; exact half_pos v
      rw [eY, hτ] at hok
      have hok := rowOk_sound G.ones G.half hτb hμ (hYb 0) hok t ht h1
      have G' : Good v n (fun t => row v Ys t ++ ρ t) o h ((Ys.map fun Y => Y % 2^((v+1)*n)) ++ P) := by
        refine ⟨G.ones, G.half, fun i => ?_, fun i t ht => ?_⟩
        · rw [getD_append, List.length_map, eY, G.regs, pack_congr (fun t _ => getD_append _ _ i)]
          simp only [row_length, row_getD]
          split <;> rfl
        · rw [getD_append, row_getD]
          split
          · exact hYb i t ht
          · exact G.bnd _ t ht
      have hw := ih G' μ hμ H t ht h1 hK hΦ
      rcases hY t with h0 | ⟨j, hj⟩
      · have := h0 0; dsimp only at this; omega
      · have e : row v Ys t = row v (tabs.getD k (false, [])).2 j :=
          ext_getD (by rw [row_length, row_length, hYl, hl]) fun i _ => by rw [row_getD, row_getD]; exact hj i
        have h0 := hj 0; dsimp only at h0
        have hval := hΦ k j (by omega) (fun hT => by have := hok.2 hT; omega)
        rw [wp]
        have : exN (row v Ys t).length fun ys => Φ k ys ∧ a.wp Φ K Q (ys ++ ρ t) := exN_intro ⟨e ▸ hval, hw⟩
        rwa [row_length, hYl] at this
    · cases H

end Tally
