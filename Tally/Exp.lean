import Tally.Lane

/-!
# Expressions on registers

`Exp.eval` is the meaning of an expression in one row. `Exp.peval` computes all rows together, on
packed columns. `Exp.peval_sound` relates the two.
-/
namespace Tally

/-- `k x`. Bignum operands are named with this instead of being forced with `forceN`: the kernel
caches the value of `x`, so using it twice costs nothing, while forcing copies the number twice. -/
def share {β : Type} (x : Nat) (k : Nat → β) : β := k x
theorem share_eq {β : Type} (x : Nat) (k : Nat → β) : share x k = k x := by cases x <;> rfl
def shareMap {α : Type} (f : Nat → Nat) (xs : List Nat) (k : List Nat → α) : α := k (xs.map f)
theorem shareMap_eq {α : Type} (f : Nat → Nat) (xs : List Nat) (k : List Nat → α) :
    shareMap f xs k = k (xs.map f) := by cases xs <;> rfl

/-- register values, newest register first -/
abbrev Env := List Nat

/-- One layer of a routing network, see `Tally.Net`. `s` is the distance, in lanes. -/
inductive Layer where
  /-- every lane takes the row `s` lanes higher; no mask bits -/
  | shr (s : Nat)
  /-- marked lanes take the row `s` lanes higher -/
  | hi (s : Nat)
  /-- marked lanes take the row `s` lanes lower -/
  | lo (s : Nat)
  /-- marked lanes exchange rows with the lane `s` higher -/
  | swap (s : Nat)

/-- How to multiply two columns lane by lane. The choice comes from untrusted code. -/
inductive How where
  /-- the second column is `c` in every lane: one multiplication -/
  | const (c : Nat)
  /-- the second column is below `2^w`: double and add over its bits -/
  | bits (w : Nat)

/-- Hints for the checker. They come from untrusted code, and programs refer to them by position. -/
inductive Hint where
  /-- for `x * y`; `swap` exchanges the roles of the operands in `how` -/
  | mul (swap : Bool) (how : How)
  /-- for `x / y` and `x % y`: the claimed column `q` of quotients, and how to compute `q * y` -/
  | quot (q : Nat) (swap : Bool) (how : How)
  /-- whether to set the registers to 0 in the rows that do not reach a branch -/
  | gate (on : Bool)
  /-- for a table lookup: layers of row copies on `lanes` lanes, each with its column of mask bits and the
  bit position there -/
  | net (lanes : Nat) (layers : List (Nat × Nat × Layer))

inductive Exp where
  | reg (i : Nat)
  | const (c : Nat)
  | add (a b : Exp)
  | sub (a b : Exp)
  /-- `a * b`; `i` is the position of the hint -/
  | mul (a b : Exp) (i : Nat)
  | div (a b : Exp) (i : Nat)
  | mod (a b : Exp) (i : Nat)
  /-- `a / 2^j` -/
  | divPow (a : Exp) (j : Nat)
  /-- `a % 2^j` -/
  | modPow (a : Exp) (j : Nat)
  | land (a b : Exp)
  | lor (a b : Exp)
  | xor (a b : Exp)
  /-- `1` if `a ≤ b`, else `0` -/
  | le (a b : Exp)
  /-- `1` if `a = b`, else `0` -/
  | eq (a b : Exp)
  /-- `a` if `c` is odd, else `b` -/
  | sel (c a b : Exp)

def Exp.eval (s : Env) : Exp → Nat
  | .reg i => s.getD i 0
  | .const c => c
  | .add a b => a.eval s + b.eval s
  | .sub a b => a.eval s - b.eval s
  | .mul a b _ => a.eval s * b.eval s
  | .div a b _ => a.eval s / b.eval s
  | .mod a b _ => a.eval s % b.eval s
  | .divPow a j => a.eval s / 2^j
  | .modPow a j => a.eval s % 2^j
  | .land a b => a.eval s &&& b.eval s
  | .lor a b => a.eval s ||| b.eval s
  | .xor a b => a.eval s ^^^ b.eval s
  | .le a b => if a.eval s ≤ b.eval s then 1 else 0
  | .eq a b => if a.eval s = b.eval s then 1 else 0
  | .sel c a b => if c.eval s % 2 = 1 then a.eval s else b.eval s

/-! ## The packed evaluator

`o` holds `1` in every lane, `h` holds `2^v` in every lane, and `P` lists the register columns. -/

/-- `x * y` by Horner's rule over the bits of `y`. `h3` holds `3 * 2^(v-1)` in every lane. -/
def horner (v o h h3 x y : Nat) : Nat → Nat → (Nat → Bool) → Bool
  | 0, acc, k => Nat.beq (acc &&& h) 0 && k acc
  | j+1, acc, k => Nat.beq (acc &&& h3) 0 &&
      share (2 * acc + (((y >>> j) &&& o) * (2^(v+1) - 1) &&& x)) fun acc => horner v o h h3 x y j acc k

def How.pmul (v o h x y : Nat) : How → (Nat → Bool) → Bool
  | .const c, k => Nat.blt c (2^v) && (Nat.beq y (c * o) &&
      ((Nat.beq c 0 || Nat.beq ((((2^v - 1) / c * o + h - x) &&& h) >>> v) o) && share (c * x) k))
  | .bits w, k => (Nat.ble 1 v && Nat.ble w v) && (Nat.beq (y &&& ((2^w - 1) * o)) y &&
      share (h + h >>> 1) fun h3 => horner v o h h3 x y w 0 k)

def How.pmulS (v o h x y : Nat) (swap : Bool) (how : How) (k : Nat → Bool) : Bool :=
  match swap with
  | false => how.pmul v o h x y k
  | true => how.pmul v o h y x k

/-- Checks the claimed quotients `q` of `x` by `y`, and passes on the remainders. -/
def quotRem (v o h x y q : Nat) (swap : Bool) (how : How) (k : Nat → Bool) : Bool :=
  Nat.ble q h && (Nat.beq (q &&& h) 0 && how.pmulS v o h q y swap fun p =>
    Nat.beq (((x + h - p) &&& h) >>> v) o && share (x - p) fun r =>
    share (o - ((r + h - y) &&& h) >>> v) fun a =>   -- `r < y`; else `y` and `q` must both be 0
    (Nat.beq a o || Nat.beq (a + ((((h - y) &&& h) >>> v) &&& (((h - q) &&& h) >>> v))) o) && k r)

def pmulH (H : List Hint) (v o h x y i : Nat) (k : Nat → Bool) : Bool :=
  match H.getD i (.gate false) with
  | .mul swap how => how.pmulS v o h x y swap k
  | _ => false

def quotRemH (H : List Hint) (v o h x y i : Nat) (k : Nat → Nat → Bool) : Bool :=
  match H.getD i (.gate false) with
  | .quot q swap how => quotRem v o h x y q swap how (k q)
  | _ => false

def Exp.peval (H : List Hint) (v o h : Nat) (P : List Nat) : Exp → (Nat → Bool) → Bool
  | .reg i, k => share (P.getD i 0) k
  | .const c, k => Nat.blt c (2^v) && share (c * o) k
  | .add a b, k => a.peval H v o h P fun x => b.peval H v o h P fun y =>
      share (x + y) fun z => Nat.beq (z &&& h) 0 && k z
  | .sub a b, k => a.peval H v o h P fun x => b.peval H v o h P fun y =>
      share (x + h - y) fun d => share (((d &&& h) >>> v) * (2^v - 1)) fun g => share (d &&& g) k
  | .mul a b i, k => a.peval H v o h P fun x => b.peval H v o h P fun y => pmulH H v o h x y i k
  | .div a b i, k => a.peval H v o h P fun x => b.peval H v o h P fun y => quotRemH H v o h x y i fun q _ => k q
  | .mod a b i, k => a.peval H v o h P fun x => b.peval H v o h P fun y => quotRemH H v o h x y i fun _ r => k r
  | .divPow a j, k => Nat.ble j v && a.peval H v o h P fun x =>
      share ((x - (x &&& ((2^j - 1) * o))) >>> j) k
  | .modPow a j, k => Nat.ble j v && a.peval H v o h P fun x => share (x &&& ((2^j - 1) * o)) k
  | .land a b, k => a.peval H v o h P fun x => b.peval H v o h P fun y => share (x &&& y) k
  | .lor a b, k => a.peval H v o h P fun x => b.peval H v o h P fun y => share (x ||| y) k
  | .xor a b, k => a.peval H v o h P fun x => b.peval H v o h P fun y => share (x ^^^ y) k
  | .le a b, k => Nat.ble 1 v && a.peval H v o h P fun x => b.peval H v o h P fun y => share (((y + h - x) &&& h) >>> v) k
  | .eq a b, k => Nat.ble 1 v && a.peval H v o h P fun x => b.peval H v o h P fun y => share (((h - (x ^^^ y)) &&& h) >>> v) k
  | .sel c a b, k => c.peval H v o h P fun z => a.peval H v o h P fun x => b.peval H v o h P fun y =>
      share (y ^^^ ((x ^^^ y) &&& ((z &&& o) * (2^(v+1) - 1)))) k

/-! ## Soundness -/

/-- the packed columns represent the rows `ρ 0, …, ρ (n-1)` -/
structure Good (v n : Nat) (ρ : Nat → Env) (o h : Nat) (P : List Nat) : Prop where
  ones : o = pack v (fun _ => 1) n
  half : h = pack v (fun _ => 2^v) n
  regs : ∀ i, P.getD i 0 = pack v (fun t => (ρ t).getD i 0) n
  bnd : ∀ i t, t < n → (ρ t).getD i 0 < 2^v

variable {v n : Nat} {ρ : Nat → Env} {o h : Nat} {P : List Nat}

theorem lt_width {x : Nat} (h : x < 2^v) : x < 2^(v+1) := by have := width_eq v; omega
theorem half_lt : 2^v < 2^(v+1) := by have := width_eq v; have := half_pos v; omega
theorem one_lt_width : 1 < 2^(v+1) := by have := width_eq v; have := half_pos v; omega
theorem bit_lt {p : Prop} [Decidable p] : (if p then 1 else 0) < 2^(v+1) := by
  have := one_lt_width (v := v); split <;> omega

theorem mul_bound {f : Nat → Nat} {c : Nat} (hf : ∀ t, t < n → f t < 2^v)
    (H : (((2^v - 1) / c * pack v (fun _ => 1) n + pack v (fun _ => 2^v) n - pack v f n)
      &&& pack v (fun _ => 2^v) n) >>> v = pack v (fun _ => 1) n) : ∀ t, t < n → c * f t < 2^v := by
  have hp := half_pos v
  have hc : (2^v - 1) / c ≤ 2^v - 1 := Nat.div_le_self ..
  rw [pack_const, pack_le (fun _ _ => by omega) (fun t ht => Nat.le_of_lt (hf t ht))] at H
  intro t ht
  have := pack_inj (fun t _ => bit_lt) (fun _ _ => one_lt_width) H t ht
  have hle : f t ≤ (2^v - 1) / c := by
    by_cases e : f t ≤ (2^v - 1) / c
    · exact e
    · simp [e] at this
  have := Nat.mul_le_mul_left c hle
  have := Nat.mul_div_le (2^v - 1) c
  omega

theorem pmul_const {f g : Nat → Nat} {c : Nat} {k : Nat → Bool} (hf : ∀ t, t < n → f t < 2^v)
    (hg : ∀ t, t < n → g t < 2^v)
    (H : (How.const c).pmul v (pack v (fun _ => 1) n) (pack v (fun _ => 2^v) n) (pack v f n) (pack v g n) k = true) :
    (∀ t, t < n → f t * g t < 2^v) ∧ k (pack v (fun t => f t * g t) n) = true := by
  rw [How.pmul, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.or_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.beq_eq,
    Nat.beq_eq, share_eq, pack_mul c f] at H
  obtain ⟨hc, hy, hb, H⟩ := H
  rw [pack_const] at hy
  have hy := pack_inj (fun t ht => lt_width (hg t ht)) (fun _ _ => lt_width hc) hy
  have hb : ∀ t, t < n → c * f t < 2^v := by
    rcases hb with rfl | hb
    · intro t _; rw [Nat.zero_mul]; exact half_pos v
    · exact mul_bound hf hb
  refine ⟨fun t ht => by rw [hy t ht, Nat.mul_comm]; exact hb t ht, ?_⟩
  rw [pack_congr (g := fun t => c * f t) (fun t ht => by rw [hy t ht, Nat.mul_comm])]
  exact H

private theorem lt_of_mask3 {u a : Nat} (ha : a < 2^(u+1+1)) (h : a &&& 3 * 2^u = 0) : a < 2^u := by
  have hp := half_pos u
  have h1 := Nat.and_div_two_pow (a := a) (b := 3 * 2^u) (n := u)
  have h2 := Nat.and_two_pow_sub_one_eq_mod (a / 2^u) 2
  have h4 : a / 2^u < 4 := Nat.div_lt_of_lt_mul (by rw [Nat.pow_succ, Nat.pow_succ] at ha; omega)
  rw [h, Nat.zero_div, Nat.mul_div_cancel _ hp] at h1
  simp only [Nat.reducePow, Nat.reduceSub] at h2
  rw [← h1, Nat.mod_eq_of_lt h4] at h2
  exact (Nat.div_eq_zero_iff_lt hp).1 h2.symm

private theorem and_two_pow (x j : Nat) : x &&& 2^j = 2^j * (x / 2^j % 2) := by
  have h1 := Nat.and_div_two_pow (a := x) (b := 2^j) (n := j)
  have h2 := Nat.and_mod_two_pow (a := x) (b := 2^j) (n := j)
  rw [Nat.div_self (Nat.two_pow_pos j), Nat.and_one_is_mod] at h1
  rw [Nat.mod_self, Nat.and_zero] at h2
  have := Nat.div_add_mod (x &&& 2^j) (2^j)
  rw [h1, h2] at this
  exact this.symm

/-- bit `j` of every lane -/
theorem pack_bit {g : Nat → Nat} {j : Nat} (hj : j < v+1) (hg : ∀ t, t < n → g t < 2^(v+1)) :
    (pack v g n >>> j) &&& pack v (fun _ => 1) n = pack v (fun t => g t / 2^j % 2) n := by
  have h2 : 2^j < 2^(v+1) := Nat.pow_lt_pow_right (by decide) hj
  have e : pack v (fun _ => 1) n = pack v (fun _ => 2^j) n >>> j := by
    rw [Nat.shiftRight_eq_div_pow, pack_congr (f := fun _ => 2^j) (g := fun _ => 2^j * 1) (fun _ _ => (Nat.mul_one _).symm),
      pack_div (Nat.two_pow_pos j)]
  rw [e, ← Nat.shiftRight_and_distrib, pack_and hg (fun _ _ => h2), Nat.shiftRight_eq_div_pow,
    pack_congr (fun t _ => and_two_pow (g t) j), pack_div (Nat.two_pow_pos j)]

/-- a 0/1 lane, spread to the whole lane, as a mask -/
theorem mask_and {b x : Nat} (hx : x < 2^(v+1)) : (2^(v+1) - 1) * (b % 2) &&& x = x * (b % 2) := by
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h]
  · simp
  · rw [Nat.mul_one, Nat.mul_one, Nat.and_comm, and_full hx]
theorem mask_lt (b : Nat) : (2^(v+1) - 1) * (b % 2) < 2^(v+1) := by
  have := half_pos (v+1)
  rcases Nat.mod_two_eq_zero_or_one b with h | h <;> rw [h] <;> omega

theorem horner_sound {u : Nat} {f g : Nat → Nat} {k : Nat → Bool} (hv : v = u+1) (hf : ∀ t, t < n → f t < 2^v)
    (hg : ∀ t, t < n → g t < 2^v) :
    ∀ j, j ≤ v → (∀ t, t < n → f t * (g t / 2^j) < 2^(v+1)) →
      horner v (pack v (fun _ => 1) n) (pack v (fun _ => 2^v) n) (pack v (fun _ => 3 * 2^u) n) (pack v f n) (pack v g n)
        j (pack v (fun t => f t * (g t / 2^j)) n) k = true →
      (∀ t, t < n → f t * g t < 2^v) ∧ k (pack v (fun t => f t * g t) n) = true := by
  have hw := width_eq v; have hw' := width_eq u; have hp := half_pos u; have hvu : 2^v = 2^(u+1) := by rw [hv]
  intro j
  induction j with
  | zero =>
    intro _ hb H
    simp only [Nat.pow_zero, Nat.div_one] at H hb
    rw [horner, Bool.and_eq_true, Nat.beq_eq] at H
    exact ⟨lt_of_mask hb H.1, H.2⟩
  | succ j ih =>
    intro hj hb H
    rw [horner, Bool.and_eq_true, Nat.beq_eq, share_eq, pack_and hb (fun _ _ => by omega), ← pack_zero (v := v) n] at H
    obtain ⟨h3, H⟩ := H
    have h3 := pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_left (hb t ht)) (fun _ _ => by omega) h3
    have h3 := fun t ht => lt_of_mask3 (u := u) (hv ▸ hb t ht) (h3 t ht)
    have key : ∀ t, t < n → 2 * (f t * (g t / 2^(j+1))) + ((2^(v+1) - 1) * (g t / 2^j % 2) &&& f t)
        = f t * (g t / 2^j) := by
      intro t ht
      have e : g t / 2^(j+1) = g t / 2^j / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hd := Nat.div_add_mod (g t / 2^j) 2
      rw [e, mask_and (lt_width (hf t ht)), Nat.mul_left_comm, ← Nat.mul_add, hd]
    rw [pack_bit (by omega) (fun t ht => lt_width (hg t ht)), Nat.mul_comm _ (2^(v+1) - 1),
      pack_mul, pack_mul, pack_and (fun t _ => mask_lt _)
        (fun t ht => lt_width (hf t ht)), pack_add, pack_congr key] at H
    refine ih (by omega) (fun t ht => ?_) H
    have := key t ht; have := h3 t ht; have := hf t ht
    have : (2^(v+1) - 1) * (g t / 2^j % 2) &&& f t ≤ f t := Nat.and_le_right
    omega

theorem low_mask {j : Nat} (hj : j ≤ v) : 2^j - 1 < 2^(v+1) := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hj
  have := half_lt (v := v); omega

theorem pmul_sound {f g : Nat → Nat} {how : How} {k : Nat → Bool} (hf : ∀ t, t < n → f t < 2^v)
    (hg : ∀ t, t < n → g t < 2^v)
    (H : how.pmul v (pack v (fun _ => 1) n) (pack v (fun _ => 2^v) n) (pack v f n) (pack v g n) k = true) :
    (∀ t, t < n → f t * g t < 2^v) ∧ k (pack v (fun t => f t * g t) n) = true := by
  cases how with
  | const c => exact pmul_const hf hg H
  | bits w =>
    rw [How.pmul, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.ble_eq, Nat.beq_eq, share_eq] at H
    obtain ⟨⟨hv, hw⟩, hy, H⟩ := H
    obtain ⟨u, hu⟩ : ∃ u, v = u + 1 := ⟨v - 1, by omega⟩
    rw [pack_const, pack_and (fun t ht => lt_width (hg t ht)) (fun _ _ => low_mask hw)] at hy
    have hy := pack_inj (fun t _ => Nat.lt_of_le_of_lt Nat.and_le_right (low_mask hw))
      (fun t ht => lt_width (hg t ht)) hy
    have h0 : ∀ t, t < n → f t * (g t / 2^w) = 0 := fun t ht => by
      have := hy t ht
      rw [Nat.and_two_pow_sub_one_eq_mod] at this
      rw [Nat.div_eq_of_lt (this ▸ Nat.mod_lt _ (Nat.two_pow_pos w)), Nat.mul_zero]
    have hvu : 2^v = 2 * 2^u := by rw [hu]; exact width_eq u
    have h3 : pack v (fun _ => 2^v) n + pack v (fun _ => 2^v) n >>> 1 = pack v (fun _ => 3 * 2^u) n := by
      rw [Nat.shiftRight_eq_div_pow, pack_congr (v := v) (n := n) (f := fun _ => 2^v) (g := fun _ => 2^1 * 2^u) (fun _ _ => hvu),
        pack_div (by decide), pack_add]
      exact pack_congr fun _ _ => by omega
    rw [h3, ← pack_zero (v := v) n, ← pack_congr h0] at H
    exact horner_sound hu hf hg w hw (fun t ht => by rw [h0 t ht]; exact half_pos _) H

theorem pmulS_sound {f g : Nat → Nat} {swap : Bool} {how : How} {k : Nat → Bool} (hf : ∀ t, t < n → f t < 2^v)
    (hg : ∀ t, t < n → g t < 2^v)
    (H : how.pmulS v (pack v (fun _ => 1) n) (pack v (fun _ => 2^v) n) (pack v f n) (pack v g n) swap k = true) :
    (∀ t, t < n → f t * g t < 2^v) ∧ k (pack v (fun t => f t * g t) n) = true := by
  cases swap with
  | false => exact pmul_sound hf hg H
  | true =>
    have := pmul_sound hg hf H
    simpa only [Nat.mul_comm (g _)] using this

theorem quotRem_sound {f g : Nat → Nat} {q : Nat} {swap : Bool} {how : How} {k : Nat → Bool}
    (hf : ∀ t, t < n → f t < 2^v) (hg : ∀ t, t < n → g t < 2^v)
    (H : quotRem v (pack v (fun _ => 1) n) (pack v (fun _ => 2^v) n) (pack v f n) (pack v g n) q swap how k = true) :
    q = pack v (fun t => f t / g t) n ∧ k (pack v (fun t => f t % g t) n) = true := by
  have hp0 := half_pos v
  rw [quotRem, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at H
  obtain ⟨hq, hqh, H⟩ := H
  have hq' : q = pack v (lane v q) n := by
    rw [pack_lane, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq (pack_lt fun _ _ => half_lt))]
  have hlane := lane_lt (v := v) q
  generalize lane v q = d at hq' hlane
  subst hq'
  have hd := lt_of_mask (f := d) (fun t ht => hlane t) hqh
  obtain ⟨hp, H⟩ := pmulS_sound hd hg H
  rw [Bool.and_eq_true, Nat.beq_eq, share_eq, share_eq, pack_le hf (fun t ht => Nat.le_of_lt (hp t ht))] at H
  obtain ⟨hle, H⟩ := H
  have hle : ∀ t, t < n → d t * g t ≤ f t := fun t ht => by
    have := pack_inj (fun t _ => bit_lt) (fun _ _ => one_lt_width) hle t ht
    by_cases e : d t * g t ≤ f t
    · exact e
    · simp [e] at this
  have hr : ∀ t, t < n → f t - d t * g t < 2^v := fun t ht => by have := hf t ht; omega
  have hz : ∀ t, t < n → (fun _ => 0) t < 2^v := fun _ _ => hp0
  have e0 : ∀ y, pack v (fun _ => 2^v) n - y = pack v (fun _ => 0) n + pack v (fun _ => 2^v) n - y := fun y => by
    rw [pack_zero, Nat.zero_add]
  rw [pack_sub hle, pack_le hr (fun t ht => Nat.le_of_lt (hg t ht)), pack_sub (fun t _ => by split <;> decide), e0 (pack v g n), e0 (pack v d n),
    pack_le hz (fun t ht => Nat.le_of_lt (hg t ht)), pack_le hz (fun t ht => Nat.le_of_lt (hd t ht)), pack_and (fun t _ => bit_lt) (fun t _ => bit_lt),
    pack_add, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at H
  obtain ⟨H1, H⟩ := H
  have hsmall : ∀ x, x ≤ 1 → x < 2^(v+1) := fun x hx => Nat.lt_of_le_of_lt hx one_lt_width
  have key : ∀ t, t < n → d t = f t / g t ∧ f t - d t * g t = f t % g t := by
    intro t ht
    have hl := hle t ht
    have : f t - d t * g t < g t ∨ g t = 0 ∧ d t = 0 := by
      rcases H1 with H1 | H1
      · have := pack_inj (fun t _ => hsmall _ (by split <;> decide)) (fun _ _ => one_lt_width) H1 t ht
        by_cases e : g t ≤ f t - d t * g t
        · simp [e] at this
        · omega
      · by_cases hg0 : g t ≤ f t - d t * g t
        · have := pack_inj (v := v) (fun t ht => ?_) (fun _ _ => one_lt_width) H1 t ht
          · by_cases e1 : g t ≤ 0 <;> by_cases e2 : d t ≤ 0 <;> simp [hg0, e1, e2] at this
            omega
          · refine hsmall _ ?_
            by_cases e : g t ≤ f t - d t * g t <;> by_cases e1 : g t ≤ 0 <;> by_cases e2 : d t ≤ 0 <;> simp [e, e1, e2]
            · omega
        · omega
    rcases this with h | ⟨h1, h2⟩
    · have := (Nat.div_mod_unique (a := f t) (b := g t) (d := d t) (c := f t - d t * g t) (by omega)).2
        ⟨by rw [Nat.mul_comm (g t)]; omega, h⟩
      exact ⟨this.1.symm, this.2.symm⟩
    · simp [h1, h2]
  rw [pack_congr (fun t ht => (key t ht).2)] at H
  exact ⟨pack_congr fun t ht => (key t ht).1, H⟩

theorem xor_eq_zero {x y : Nat} : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have := congrArg (x ^^^ ·) h
    simpa only [← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor, Nat.xor_zero, eq_comm] using this
  · intro h; rw [h, Nat.xor_self]

/-- what `sel` computes in one lane -/
theorem sel_lane {b x y : Nat} (hx : x < 2^(v+1)) (hy : y < 2^(v+1)) :
    y ^^^ ((x ^^^ y) &&& (2^(v+1) - 1) * (b % 2)) = if b % 2 = 1 then x else y := by
  rw [Nat.and_comm, mask_and (Nat.xor_lt_two_pow hx hy)]
  split
  · rename_i h; rw [h, Nat.mul_one, Nat.xor_comm x, ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
  · rename_i h; rw [show b % 2 = 0 by omega, Nat.mul_zero, Nat.xor_zero]

theorem Exp.peval_sound (G : Good v n ρ o h P) {Hs : List Hint} (e : Exp) : ∀ (k : Nat → Bool), e.peval Hs v o h P k = true →
    (∀ t, t < n → e.eval (ρ t) < 2^v) ∧ k (pack v (fun t => e.eval (ρ t)) n) = true := by
  have hp0 := half_pos v; have hw := width_eq v
  induction e with
  | reg i => intro k H; rw [peval, share_eq, G.regs] at H; exact ⟨fun t ht => G.bnd i t ht, H⟩
  | const c =>
    intro k H; rw [peval, Bool.and_eq_true, share_eq, G.ones, pack_const] at H
    exact ⟨fun _ _ => by simpa [Nat.blt_eq, eval] using H.1, H.2⟩
  | add a b iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [share_eq, Bool.and_eq_true, Nat.beq_eq, G.half, pack_add] at H
    exact ⟨lt_of_mask (f := fun t => a.eval (ρ t) + b.eval (ρ t))
      (fun t ht => by have := ha t ht; have := hb t ht; omega) H.1, H.2⟩
  | sub a b iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    simp only [share_eq] at H
    rw [G.half, pack_le ha (fun t ht => Nat.le_of_lt (hb t ht)), Nat.mul_comm, pack_mul, pack_add,
      pack_sub (fun t ht => by have := hb t ht; omega),
      pack_and (fun t ht => by have := ha t ht; omega) (fun t _ => by split <;> omega)] at H
    refine ⟨fun t ht => by have := ha t ht; simp only [eval]; omega, ?_⟩
    rw [pack_congr (g := fun t => (a.sub b).eval (ρ t))] at H
    · exact H
    intro t ht
    have h1 := ha t ht; have h2 := hb t ht
    simp only [eval]
    split
    · rw [Nat.mul_one, Nat.and_two_pow_sub_one_eq_mod,
        show a.eval (ρ t) + 2^v - b.eval (ρ t) = (a.eval (ρ t) - b.eval (ρ t)) + 2^v by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    · rw [Nat.mul_zero, Nat.and_zero]; omega
  | mul a b i iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [G.ones, G.half, pmulH] at H
    split at H
    · exact pmulS_sound ha hb H
    · cases H
  | div a b i iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [G.ones, G.half, quotRemH] at H
    split at H
    · obtain ⟨hq, H⟩ := quotRem_sound ha hb H
      exact ⟨fun t ht => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (ha t ht), hq ▸ H⟩
    · cases H
  | mod a b i iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [G.ones, G.half, quotRemH] at H
    split at H
    · exact ⟨fun t ht => Nat.lt_of_le_of_lt (Nat.mod_le ..) (ha t ht), (quotRem_sound ha hb H).2⟩
    · cases H
  | divPow a j iha =>
    intro k H; rw [peval, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨hj, H⟩ := H
    obtain ⟨ha, H⟩ := iha _ H
    rw [share_eq, G.ones, pack_const, pack_and (fun t ht => lt_width (ha t ht)) (fun _ _ => low_mask hj),
      pack_sub (fun t _ => Nat.and_le_left), Nat.shiftRight_eq_div_pow,
      pack_congr (g := fun t => 2^j * (a.eval (ρ t) / 2^j)) (fun t _ => by
        rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.div_add_mod (a.eval (ρ t)) (2^j); omega),
      pack_div (Nat.two_pow_pos j)] at H
    exact ⟨fun t ht => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (ha t ht), H⟩
  | modPow a j iha =>
    intro k H; rw [peval, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨hj, H⟩ := H
    obtain ⟨ha, H⟩ := iha _ H
    rw [share_eq, G.ones, pack_const, pack_and (fun t ht => lt_width (ha t ht)) (fun _ _ => low_mask hj),
      pack_congr (g := fun t => a.eval (ρ t) % 2^j) (fun t _ => Nat.and_two_pow_sub_one_eq_mod ..)] at H
    exact ⟨fun t ht => Nat.lt_of_le_of_lt (Nat.mod_le ..) (ha t ht), H⟩
  | land a b iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [share_eq, pack_and (fun t ht => lt_width (ha t ht)) (fun t ht => lt_width (hb t ht))] at H
    exact ⟨fun t ht => Nat.and_lt_two_pow _ (hb t ht), H⟩
  | lor a b iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [share_eq, pack_or (fun t ht => lt_width (ha t ht)) (fun t ht => lt_width (hb t ht))] at H
    exact ⟨fun t ht => Nat.or_lt_two_pow (ha t ht) (hb t ht), H⟩
  | xor a b iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [share_eq, pack_xor (fun t ht => lt_width (ha t ht)) (fun t ht => lt_width (hb t ht))] at H
    exact ⟨fun t ht => Nat.xor_lt_two_pow (ha t ht) (hb t ht), H⟩
  | le a b iha ihb =>
    intro k H; rw [peval, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨hv, H⟩ := H
    have h1 : 1 < 2^v := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (n := 2) (by decide) hv)
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [share_eq, G.half, pack_le hb (fun t ht => Nat.le_of_lt (ha t ht))] at H
    exact ⟨fun t _ => by simp only [eval]; split <;> omega, H⟩
  | eq a b iha ihb =>
    intro k H; rw [peval, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨hv, H⟩ := H
    have h1 : 1 < 2^v := Nat.lt_of_lt_of_le (by decide) (Nat.pow_le_pow_right (n := 2) (by decide) hv)
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [share_eq, G.half, pack_xor (fun t ht => lt_width (ha t ht)) (fun t ht => lt_width (hb t ht)),
      show ∀ y, pack v (fun _ => 2^v) n - y = pack v (fun _ => 0) n + pack v (fun _ => 2^v) n - y from fun y => by
        rw [pack_zero, Nat.zero_add],
      pack_le (fun _ _ => hp0) (fun t ht => Nat.le_of_lt (Nat.xor_lt_two_pow (ha t ht) (hb t ht)))] at H
    refine ⟨fun t _ => by simp only [eval]; split <;> omega, ?_⟩
    rw [pack_congr (g := fun t => (a.eq b).eval (ρ t)) (fun t _ => ?_)] at H
    · exact H
    · simp only [eval, Nat.le_zero, xor_eq_zero]
  | sel c a b ihc iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨hc, H⟩ := ihc _ H; obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    have hx : ∀ t, t < n → a.eval (ρ t) ^^^ b.eval (ρ t) < 2^(v+1) :=
      fun t ht => Nat.xor_lt_two_pow (lt_width (ha t ht)) (lt_width (hb t ht))
    rw [share_eq, G.ones, pack_and (fun t ht => lt_width (hc t ht)) (fun _ _ => one_lt_width),
      pack_congr (fun t _ => Nat.and_one_is_mod _), Nat.mul_comm, pack_mul,
      pack_xor (fun t ht => lt_width (ha t ht)) (fun t ht => lt_width (hb t ht)), pack_and hx (fun t _ => mask_lt _),
      pack_xor (fun t ht => lt_width (hb t ht)) (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_left (hx t ht)),
      pack_congr (fun t ht => sel_lane (lt_width (ha t ht)) (lt_width (hb t ht)))] at H
    exact ⟨fun t ht => by simp only [eval]; split; exact ha t ht; exact hb t ht, H⟩

end Tally
