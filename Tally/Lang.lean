import Tally.Pack

/-!
# A small language for loop bodies

`Tree` describes the body of a tail-recursive function on `Nat` registers. `Tree.denote` is its
meaning. `Tree.check` checks *all* steps of an execution together, using bignum operations on packed
columns. `trace_sound` proves, once for every program, that an accepted trace gives the result.
-/
namespace Tally

/-- `k x`. Bignum operands are named with this instead of being forced with `forceN`: the kernel
caches the value of `x`, so using it twice costs nothing, while forcing copies the number twice. -/
def share {β : Type} (x : Nat) (k : Nat → β) : β := k x
theorem share_eq {β : Type} (x : Nat) (k : Nat → β) : share x k = k x := by cases x <;> rfl
def shareMap {α : Type} (f : Nat → Nat) (xs : List Nat) (k : List Nat → α) : α := k (xs.map f)
theorem shareMap_eq {α : Type} (f : Nat → Nat) (xs : List Nat) (k : List Nat → α) :
    shareMap f xs k = k (xs.map f) := by cases xs <;> rfl

/-- a loop state: register index ↦ value -/
abbrev State := Nat → Nat

/-- How to multiply two columns lane by lane. The choice comes from untrusted code. -/
inductive How where
  /-- the second column is `c` in every lane: one multiplication -/
  | const (c : Nat)
  /-- the second column is below `2^w`: double and add over its bits -/
  | bits (w : Nat)

inductive Exp where
  | reg (i : Nat)
  | const (c : Nat)
  | add (a b : Exp)
  | sub (a b : Exp)
  /-- `a * c` for a constant `c` -/
  | mulc (a : Exp) (c : Nat)
  /-- `c * a` for a constant `c` -/
  | cmul (c : Nat) (a : Exp)
  /-- `a / 2^j` -/
  | divPow (a : Exp) (j : Nat)
  /-- `a % 2^j` -/
  | modPow (a : Exp) (j : Nat)
  /-- `a * b`; `swap` exchanges the roles of the operands in `how` -/
  | mul (a b : Exp) (swap : Bool) (how : How)
  /-- `a / b`, where `q` is the claimed column of quotients; `how` is for `q * b` -/
  | div (a b : Exp) (q : Nat) (swap : Bool) (how : How)
  /-- `a % b`, likewise -/
  | mod (a b : Exp) (q : Nat) (swap : Bool) (how : How)

def Exp.eval (s : State) : Exp → Nat
  | .reg i => s i
  | .const c => c
  | .add a b => a.eval s + b.eval s
  | .sub a b => a.eval s - b.eval s
  | .mulc a c => a.eval s * c
  | .cmul c a => c * a.eval s
  | .divPow a j => a.eval s / 2^j
  | .modPow a j => a.eval s % 2^j
  | .mul a b _ _ => a.eval s * b.eval s
  | .div a b _ _ _ => a.eval s / b.eval s
  | .mod a b _ _ _ => a.eval s % b.eval s

inductive Cond where
  | eq (a b : Exp)
  | lt (a b : Exp)
  | le (a b : Exp)
  | not (c : Cond)
  | and (c d : Cond)
  | or (c d : Cond)

def Cond.denote (s : State) : Cond → Prop
  | .eq a b => a.eval s = b.eval s
  | .lt a b => a.eval s < b.eval s
  | .le a b => a.eval s ≤ b.eval s
  | .not c => ¬ c.denote s
  | .and c d => c.denote s ∧ d.denote s
  | .or c d => c.denote s ∨ d.denote s

/-- Uses the instances that `if` picks for the corresponding source conditions, so that
a reified body is definitionally equal to the source. -/
instance Cond.dec (s : State) : (c : Cond) → Decidable (c.denote s)
  | .eq a b => instDecidableEqNat (a.eval s) (b.eval s)
  | .lt a b => Nat.decLt (a.eval s) (b.eval s)
  | .le a b => Nat.decLe (a.eval s) (b.eval s)
  | .not c => @instDecidableNot _ (Cond.dec s c)
  | .and c d => @instDecidableAnd _ _ (Cond.dec s c) (Cond.dec s d)
  | .or c d => @instDecidableOr _ _ (Cond.dec s c) (Cond.dec s d)

/-- The body of a tail-recursive function with results in `α`. -/
inductive Tree (α : Type) where
  /-- A result. Only the last state needs it, so it can be any function of the state. -/
  | ret (g : State → α)
  /-- the recursive call; entry `i` is the new value of register `i` -/
  | call (es : List Exp)
  | ite (c : Cond) (a b : Tree α)
  /-- `a`, checked with all registers set to 0 in the steps that do not reach it, so that values
  which are never computed cannot overflow -/
  | gate (a : Tree α)

variable {α : Type}

def Tree.denote (F : State → α) (s : State) : Tree α → α
  | .ret g => g s
  | .call es => F fun i => (es.getD i (.const 0)).eval s
  | .ite c a b => if c.denote s then a.denote F s else b.denote F s
  | .gate a => a.denote F s

/-! ## The packed checker

`o` holds `1` in every lane, `h` holds `2^63` in every lane, and `P i` is the column of register `i`. -/

/-- `x * y` by Horner's rule over the bits of `y`. `h3` holds `3 * 2^62` in every lane. -/
def horner (o h h3 x y : Nat) : Nat → Nat → (Nat → Bool) → Bool
  | 0, acc, k => Nat.beq (acc &&& h) 0 && k acc
  | j+1, acc, k => Nat.beq (acc &&& h3) 0 &&
      share (2 * acc + (((y >>> j) &&& o) * 18446744073709551615 &&& x)) fun acc => horner o h h3 x y j acc k

def How.pmul (o h x y : Nat) : How → (Nat → Bool) → Bool
  | .const c, k => Nat.blt c ℍ && (Nat.beq y (c * o) &&
      (Nat.beq (((9223372036854775807 / c * o + h - x) &&& h) >>> 63) o && share (c * x) k))
  | .bits w, k => Nat.ble w 63 && (Nat.beq (y &&& ((2^w - 1) * o)) y &&
      share (h + h >>> 1) fun h3 => horner o h h3 x y w 0 k)

def How.pmulS (o h x y : Nat) (swap : Bool) (how : How) (k : Nat → Bool) : Bool :=
  match swap with
  | false => how.pmul o h x y k
  | true => how.pmul o h y x k

/-- Checks the claimed quotients `q` of `x` by `y`, and passes on the remainders. -/
def quotRem (o h x y q : Nat) (swap : Bool) (how : How) (k : Nat → Bool) : Bool :=
  Nat.ble q h && (Nat.beq (q &&& h) 0 && how.pmulS o h q y swap fun p =>
    Nat.beq (((x + h - p) &&& h) >>> 63) o && share (x - p) fun r =>
    share (o - ((r + h - y) &&& h) >>> 63) fun a =>   -- `r < y`; else `y` and `q` must both be 0
    (Nat.beq a o || Nat.beq (a + ((((h - y) &&& h) >>> 63) &&& (((h - q) &&& h) >>> 63))) o) && k r)

def Exp.peval (o h : Nat) (P : State) : Exp → (Nat → Bool) → Bool
  | .reg i, k => share (P i) k
  | .const c, k => Nat.blt c ℍ && share (c * o) k
  | .add a b, k => a.peval o h P fun x => b.peval o h P fun y =>
      share (x + y) fun z => Nat.beq (z &&& h) 0 && k z
  | .sub a b, k => a.peval o h P fun x => b.peval o h P fun y =>
      share (x + h - y) fun d => share (((d &&& h) >>> 63) * 9223372036854775807) fun g => share (d &&& g) k
  | .mulc a c, k => a.peval o h P fun x =>
      Nat.beq (((9223372036854775807 / c * o + h - x) &&& h) >>> 63) o && share (c * x) k
  | .cmul c a, k => a.peval o h P fun x =>
      Nat.beq (((9223372036854775807 / c * o + h - x) &&& h) >>> 63) o && share (c * x) k
  | .divPow a j, k => Nat.ble j 63 && a.peval o h P fun x =>
      share ((x - (x &&& ((2^j - 1) * o))) >>> j) k
  | .modPow a j, k => Nat.ble j 63 && a.peval o h P fun x => share (x &&& ((2^j - 1) * o)) k
  | .mul a b swap how, k => a.peval o h P fun x => b.peval o h P fun y => how.pmulS o h x y swap k
  | .div a b q swap how, k => a.peval o h P fun x => b.peval o h P fun y =>
      quotRem o h x y q swap how fun _ => k q
  | .mod a b q swap how, k => a.peval o h P fun x => b.peval o h P fun y => quotRem o h x y q swap how k

/-- the condition as 0/1 lanes -/
def Cond.peval (o h : Nat) (P : State) : Cond → (Nat → Bool) → Bool
  | .eq a b, k => a.peval o h P fun x => b.peval o h P fun y =>
      share ((((x + h - y) &&& h) >>> 63) &&& (((y + h - x) &&& h) >>> 63)) k
  | .lt a b, k => a.peval o h P fun x => b.peval o h P fun y => share (o - ((x + h - y) &&& h) >>> 63) k
  | .le a b, k => a.peval o h P fun x => b.peval o h P fun y => share (((y + h - x) &&& h) >>> 63) k
  | .not c, k => c.peval o h P fun x => share (o - x) k
  | .and c d, k => c.peval o h P fun x => d.peval o h P fun y => share (x &&& y) k
  | .or c d, k => c.peval o h P fun x => d.peval o h P fun y => share (o - ((o - x) &&& (o - y))) k

def allB : Nat → (Nat → Bool) → Bool
  | 0, _ => true
  | n+1, p => p n && allB n p

/-- `m` marks, with 0/1 lanes, the steps that reach this subtree. `S i` is column `i` one step later. -/
def Tree.check (o h : Nat) (S : State) (r : Nat) : Tree α → State → Nat → Bool
  | .ret _, _, m => Nat.beq m 0
  | .call es, P, m => Nat.ble es.length r && share (m * 18446744073709551615) fun M =>
      allB r fun i => (es.getD i (.const 0)).peval o h P fun v => Nat.beq (v &&& M) (S i &&& M)
  | .ite c a b, P, m => c.peval o h P fun x => share (m &&& x) fun m1 => share (m - m1) fun m2 =>
      a.check o h S r P m1 && b.check o h S r P m2
  | .gate a, P, m => share (m * 18446744073709551615) fun M =>
      shareMap (fun i => P i &&& M) (List.range r) fun Ps => a.check o h S r (fun i => Ps.getD i 0) m

/-- the last state returns `v` -/
def Tree.outB [DecidableEq α] (s : State) (v : α) : Tree α → Bool
  | .ret g => decide (g s = v)
  | .call _ => false
  | .ite c a b => if c.denote s then a.outB s v else b.outB s v
  | .gate a => a.outB s v

/-- Checks `n` steps from `s0` to `s1`. `Rs`: one packed column per register, with `n+1` rows. -/
def traceCheck (T : Tree α) (Rs s0 s1 : List Nat) (n : Nat) : Bool :=
  share (1 <<< (64*n)) fun Wn =>   -- not `2^(64*n)`: the kernel's size guard overestimates powers
  share ((Wn - 1) / 18446744073709551615) fun o => share (o * ℍ) fun h =>
  shareMap (fun R => R % Wn) Rs fun Ps => shareMap (fun R => R >>> 64 % Wn) Rs fun Ss =>
  Nat.beq s0.length Rs.length && (Nat.beq s1.length Rs.length &&
  (allB Rs.length (fun i => Nat.beq (Ps.getD i 0 &&& h) 0) &&
  (allB Rs.length (fun i => Nat.beq (Rs.getD i 0 % 𝕎) (s0.getD i 0)) &&
  (allB Rs.length (fun i => Nat.beq (Rs.getD i 0 / Wn % 𝕎) (s1.getD i 0)) &&
  T.check o h (fun i => Ss.getD i 0) Rs.length (fun i => Ps.getD i 0) o))))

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

theorem pack_const (c n : Nat) : c * pack (fun _ => 1) n = pack (fun _ => c) n := by
  rw [pack_mul]; simp

/-- the packed columns represent the rows `ρ 0, …, ρ (n-1)` -/
structure Good (n : Nat) (ρ : Nat → State) (o h : Nat) (P : State) : Prop where
  ones : o = pack (fun _ => 1) n
  half : h = pack (fun _ => ℍ) n
  regs : ∀ i, P i = pack (fun t => ρ t i) n
  bnd : ∀ i t, t < n → ρ t i < ℍ

variable {n : Nat} {ρ : Nat → State} {o h : Nat} {P : State}

theorem mul_bound {f : Nat → Nat} {c : Nat} (hf : ∀ t, t < n → f t < ℍ)
    (H : ((9223372036854775807 / c * pack (fun _ => 1) n + pack (fun _ => ℍ) n - pack f n)
      &&& pack (fun _ => ℍ) n) >>> 63 = pack (fun _ => 1) n) : ∀ t, t < n → c * f t < ℍ := by
  have hc : 9223372036854775807 / c ≤ 9223372036854775807 := Nat.div_le_self ..
  rw [pack_const, pack_le (fun _ _ => by omega) hf] at H
  intro t ht
  have := pack_inj (fun t _ => by split <;> decide) (fun _ _ => by decide) H t ht
  have hle : f t ≤ 9223372036854775807 / c := by
    by_cases e : f t ≤ 9223372036854775807 / c
    · exact e
    · simp [e] at this
  have := Nat.mul_le_mul_left c hle
  have := Nat.mul_div_le 9223372036854775807 c
  omega

theorem pmul_const {f g : Nat → Nat} {c : Nat} {k : Nat → Bool} (hf : ∀ t, t < n → f t < ℍ)
    (hg : ∀ t, t < n → g t < ℍ)
    (H : (How.const c).pmul (pack (fun _ => 1) n) (pack (fun _ => ℍ) n) (pack f n) (pack g n) k = true) :
    (∀ t, t < n → f t * g t < ℍ) ∧ k (pack (fun t => f t * g t) n) = true := by
  rw [How.pmul, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Nat.blt_eq, Nat.beq_eq, Nat.beq_eq,
    share_eq, pack_mul c f] at H
  obtain ⟨hc, hy, hb, H⟩ := H
  rw [pack_const] at hy
  have hy := pack_inj (fun t ht => by have := hg t ht; omega) (fun _ _ => by omega) hy
  have hb := mul_bound hf hb
  refine ⟨fun t ht => by rw [hy t ht, Nat.mul_comm]; exact hb t ht, ?_⟩
  rw [pack_congr (g := fun t => c * f t) (fun t ht => by rw [hy t ht, Nat.mul_comm])]
  exact H

private theorem lt_of_mask3 {a : Nat} (ha : a < 𝕎) (h : a &&& 13835058055282163712 = 0) : a < 4611686018427387904 := by
  have h1 := Nat.and_div_two_pow (a := a) (b := 13835058055282163712) (n := 62)
  have h2 := Nat.and_two_pow_sub_one_eq_mod (a / 4611686018427387904) 2
  simp only [Nat.reducePow, Nat.reduceSub, Nat.reduceDiv, h, Nat.zero_div] at h1 h2
  omega

private theorem and_two_pow (x j : Nat) : x &&& 2^j = 2^j * (x / 2^j % 2) := by
  have h1 := Nat.and_div_two_pow (a := x) (b := 2^j) (n := j)
  have h2 := Nat.and_mod_two_pow (a := x) (b := 2^j) (n := j)
  rw [Nat.div_self (Nat.two_pow_pos j), Nat.and_one_is_mod] at h1
  rw [Nat.mod_self, Nat.and_zero] at h2
  have := Nat.div_add_mod (x &&& 2^j) (2^j)
  rw [h1, h2] at this
  exact this.symm

/-- bit `j` of every lane -/
theorem pack_bit {g : Nat → Nat} {j : Nat} (hj : j < 64) (hg : ∀ t, t < n → g t < 𝕎) :
    (pack g n >>> j) &&& pack (fun _ => 1) n = pack (fun t => g t / 2^j % 2) n := by
  have h2 : 2^j < 𝕎 := by
    have := Nat.pow_lt_pow_right (a := 2) (by decide) hj
    simpa only [Nat.reducePow] using this
  have e : pack (fun _ => 1) n = pack (fun _ => 2^j) n >>> j := by
    rw [Nat.shiftRight_eq_div_pow, pack_congr (f := fun _ => 2^j) (g := fun _ => 2^j * 1) (fun _ _ => (Nat.mul_one _).symm),
      pack_div (Nat.two_pow_pos j)]
  rw [e, ← Nat.shiftRight_and_distrib, pack_and hg (fun _ _ => h2), Nat.shiftRight_eq_div_pow,
    pack_congr (fun t _ => and_two_pow (g t) j), pack_div (Nat.two_pow_pos j)]

theorem horner_sound {f g : Nat → Nat} {k : Nat → Bool} (hf : ∀ t, t < n → f t < ℍ) (hg : ∀ t, t < n → g t < ℍ) :
    ∀ j, j ≤ 63 → (∀ t, t < n → f t * (g t / 2^j) < 𝕎) →
      horner (pack (fun _ => 1) n) (pack (fun _ => ℍ) n) (pack (fun _ => 13835058055282163712) n) (pack f n) (pack g n)
        j (pack (fun t => f t * (g t / 2^j)) n) k = true →
      (∀ t, t < n → f t * g t < ℍ) ∧ k (pack (fun t => f t * g t) n) = true := by
  intro j
  induction j with
  | zero =>
    intro _ hb H
    simp only [Nat.pow_zero, Nat.div_one] at H hb
    rw [horner, Bool.and_eq_true, Nat.beq_eq] at H
    exact ⟨lt_of_mask hb H.1, H.2⟩
  | succ j ih =>
    intro hj hb H
    rw [horner, Bool.and_eq_true, Nat.beq_eq, share_eq, pack_and hb (fun _ _ => by decide), ← pack_zero n] at H
    obtain ⟨h3, H⟩ := H
    have h3 := pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_left (hb t ht)) (fun _ _ => by decide) h3
    have h3 := fun t ht => lt_of_mask3 (hb t ht) (h3 t ht)
    have hbit : ∀ t, g t / 2^j % 2 * 18446744073709551615 &&& f t ≤ f t := fun t => Nat.and_le_right
    have key : ∀ t, t < n → 2 * (f t * (g t / 2^(j+1))) + (18446744073709551615 * (g t / 2^j % 2) &&& f t)
        = f t * (g t / 2^j) := by
      intro t ht
      have e : g t / 2^(j+1) = g t / 2^j / 2 := by rw [Nat.pow_succ, Nat.div_div_eq_div_mul]
      have hd := Nat.div_add_mod (g t / 2^j) 2
      have ha : (18446744073709551615 * (g t / 2^j % 2) &&& f t) = f t * (g t / 2^j % 2) := by
        have := hf t ht
        rcases Nat.mod_two_eq_zero_or_one (g t / 2^j) with h | h <;> rw [h]
        · simp
        · rw [Nat.mul_one, Nat.mul_one, Nat.and_comm, and_full (by omega)]
      rw [e, ha, Nat.mul_left_comm, ← Nat.mul_add, hd]
    rw [pack_bit (by omega) (fun t ht => by have := hg t ht; omega), Nat.mul_comm _ 18446744073709551615,
      pack_mul, pack_mul, pack_and (fun t _ => by have := Nat.mod_lt (g t / 2^j) (y := 2) (by decide); omega)
        (fun t ht => by have := hf t ht; omega), pack_add, pack_congr key] at H
    refine ih (by omega) (fun t ht => ?_) H
    have := key t ht; have := h3 t ht; have := hf t ht
    have : 18446744073709551615 * (g t / 2^j % 2) &&& f t ≤ f t := Nat.and_le_right
    omega

theorem low_mask {j : Nat} (hj : j ≤ 63) : 2^j - 1 < 𝕎 := by
  have := Nat.pow_le_pow_right (n := 2) (by decide) hj
  simp only [Nat.reducePow] at this; omega

theorem pmul_sound {f g : Nat → Nat} {how : How} {k : Nat → Bool} (hf : ∀ t, t < n → f t < ℍ)
    (hg : ∀ t, t < n → g t < ℍ)
    (H : how.pmul (pack (fun _ => 1) n) (pack (fun _ => ℍ) n) (pack f n) (pack g n) k = true) :
    (∀ t, t < n → f t * g t < ℍ) ∧ k (pack (fun t => f t * g t) n) = true := by
  cases how with
  | const c => exact pmul_const hf hg H
  | bits w =>
    rw [How.pmul, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq, share_eq] at H
    obtain ⟨hw, hy, H⟩ := H
    rw [pack_const, pack_and (fun t ht => by have := hg t ht; omega) (fun _ _ => low_mask hw)] at hy
    have hy := pack_inj (fun t _ => Nat.lt_of_le_of_lt Nat.and_le_right (low_mask hw))
      (fun t ht => by have := hg t ht; omega) hy
    have h0 : ∀ t, t < n → f t * (g t / 2^w) = 0 := fun t ht => by
      have := hy t ht
      rw [Nat.and_two_pow_sub_one_eq_mod] at this
      rw [Nat.div_eq_of_lt (this ▸ Nat.mod_lt _ (Nat.two_pow_pos w)), Nat.mul_zero]
    have h3 : pack (fun _ => ℍ) n + pack (fun _ => ℍ) n >>> 1 = pack (fun _ => 13835058055282163712) n := by
      rw [Nat.shiftRight_eq_div_pow, ← pack_const ℍ, show ℍ = 2^1 * 4611686018427387904 from rfl, Nat.mul_assoc,
        Nat.mul_div_cancel_left _ (by decide), ← Nat.mul_assoc, ← Nat.add_mul, pack_const]
    rw [h3, ← pack_zero n, ← pack_congr h0] at H
    exact horner_sound hf hg w hw (fun t ht => by rw [h0 t ht]; decide) H

theorem pmulS_sound {f g : Nat → Nat} {swap : Bool} {how : How} {k : Nat → Bool} (hf : ∀ t, t < n → f t < ℍ)
    (hg : ∀ t, t < n → g t < ℍ)
    (H : how.pmulS (pack (fun _ => 1) n) (pack (fun _ => ℍ) n) (pack f n) (pack g n) swap k = true) :
    (∀ t, t < n → f t * g t < ℍ) ∧ k (pack (fun t => f t * g t) n) = true := by
  cases swap with
  | false => exact pmul_sound hf hg H
  | true =>
    have := pmul_sound hg hf H
    simpa only [Nat.mul_comm (g _)] using this

theorem quotRem_sound {f g : Nat → Nat} {q : Nat} {swap : Bool} {how : How} {k : Nat → Bool}
    (hf : ∀ t, t < n → f t < ℍ) (hg : ∀ t, t < n → g t < ℍ)
    (H : quotRem (pack (fun _ => 1) n) (pack (fun _ => ℍ) n) (pack f n) (pack g n) q swap how k = true) :
    q = pack (fun t => f t / g t) n ∧ k (pack (fun t => f t % g t) n) = true := by
  rw [quotRem, Bool.and_eq_true, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at H
  obtain ⟨hq, hqh, H⟩ := H
  have hq' : q = pack (lane q) n := by
    rw [pack_lane, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt hq (pack_lt fun _ _ => by decide))]
  have hlane := lane_lt q
  generalize lane q = d at hq' hlane
  subst hq'
  have hd := lt_of_mask (f := d) (fun t ht => ?lane) hqh
  case lane => exact hlane t
  obtain ⟨hp, H⟩ := pmulS_sound hd hg H
  rw [Bool.and_eq_true, Nat.beq_eq, share_eq, share_eq, pack_le hf hp] at H
  obtain ⟨hle, H⟩ := H
  have hle : ∀ t, t < n → d t * g t ≤ f t := fun t ht => by
    have := pack_inj (fun t _ => by split <;> decide) (fun _ _ => by decide) hle t ht
    by_cases e : d t * g t ≤ f t
    · exact e
    · simp [e] at this
  have hr : ∀ t, t < n → f t - d t * g t < ℍ := fun t ht => by have := hf t ht; omega
  have hz : ∀ t, t < n → (fun _ => 0) t < ℍ := fun _ _ => (by decide : 0 < ℍ)
  have e0 : ∀ y, pack (fun _ => ℍ) n - y = pack (fun _ => 0) n + pack (fun _ => ℍ) n - y := fun y => by
    rw [pack_zero, Nat.zero_add]
  rw [pack_sub hle, pack_le hr hg, pack_sub (fun t _ => by split <;> decide), e0 (pack g n), e0 (pack d n),
    pack_le hz hg, pack_le hz hd, pack_and (fun t _ => by split <;> decide) (fun t _ => by split <;> decide),
    pack_add, Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq, Nat.beq_eq] at H
  obtain ⟨H1, H⟩ := H
  have key : ∀ t, t < n → d t = f t / g t ∧ f t - d t * g t = f t % g t := by
    intro t ht
    have hl := hle t ht
    have : f t - d t * g t < g t ∨ g t = 0 ∧ d t = 0 := by
      rcases H1 with H1 | H1
      · have := pack_inj (fun t _ => by split <;> decide) (fun _ _ => by decide) H1 t ht
        by_cases e : g t ≤ f t - d t * g t
        · simp [e] at this
        · omega
      · have := pack_inj (fun t _ => by split <;> split <;> split <;> decide) (fun _ _ => by decide) H1 t ht
        by_cases e : g t ≤ f t - d t * g t
        · by_cases e1 : g t ≤ 0 <;> by_cases e2 : d t ≤ 0 <;> simp [e, e1, e2] at this
          omega
        · omega
    rcases this with h | ⟨h1, h2⟩
    · have := (Nat.div_mod_unique (a := f t) (b := g t) (d := d t) (c := f t - d t * g t) (by omega)).2
        ⟨by rw [Nat.mul_comm (g t)]; omega, h⟩
      exact ⟨this.1.symm, this.2.symm⟩
    · simp [h1, h2]
  rw [pack_congr (fun t ht => (key t ht).2)] at H
  exact ⟨pack_congr fun t ht => (key t ht).1, H⟩

theorem Exp.peval_sound (G : Good n ρ o h P) (e : Exp) : ∀ (k : Nat → Bool), e.peval o h P k = true →
    (∀ t, t < n → e.eval (ρ t) < ℍ) ∧ k (pack (fun t => e.eval (ρ t)) n) = true := by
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
    rw [G.half, pack_le ha hb, Nat.mul_comm, pack_mul, pack_add,
      pack_sub (fun t ht => by have := hb t ht; omega),
      pack_and (fun t ht => by have := ha t ht; omega) (fun t _ => by split <;> decide)] at H
    refine ⟨fun t ht => by have := ha t ht; simp only [eval]; omega, ?_⟩
    rw [pack_congr (g := fun t => (a.sub b).eval (ρ t))] at H
    · exact H
    intro t ht
    have h1 := ha t ht; have h2 := hb t ht
    simp only [eval]
    split
    · rw [Nat.mul_one, and_low]; omega
    · rw [Nat.mul_zero, Nat.and_zero]; omega
  | mulc a c iha =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H
    rw [share_eq, Bool.and_eq_true, Nat.beq_eq, G.half, G.ones, pack_mul c] at H
    have := mul_bound ha H.1
    simp only [eval, Nat.mul_comm _ c]
    exact ⟨this, H.2⟩
  | cmul c a iha =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H
    rw [share_eq, Bool.and_eq_true, Nat.beq_eq, G.half, G.ones, pack_mul c] at H
    exact ⟨mul_bound ha H.1, H.2⟩
  | divPow a j iha =>
    intro k H; rw [peval, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨hj, H⟩ := H
    obtain ⟨ha, H⟩ := iha _ H
    rw [share_eq, G.ones, pack_const, pack_and (fun t ht => by have := ha t ht; omega) (fun _ _ => low_mask hj),
      pack_sub (fun t _ => Nat.and_le_left), Nat.shiftRight_eq_div_pow,
      pack_congr (g := fun t => 2^j * (a.eval (ρ t) / 2^j)) (fun t _ => by
        rw [Nat.and_two_pow_sub_one_eq_mod]; have := Nat.div_add_mod (a.eval (ρ t)) (2^j); omega),
      pack_div (Nat.two_pow_pos j)] at H
    exact ⟨fun t ht => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (ha t ht), H⟩
  | modPow a j iha =>
    intro k H; rw [peval, Bool.and_eq_true, Nat.ble_eq] at H
    obtain ⟨hj, H⟩ := H
    obtain ⟨ha, H⟩ := iha _ H
    rw [share_eq, G.ones, pack_const, pack_and (fun t ht => by have := ha t ht; omega) (fun _ _ => low_mask hj),
      pack_congr (g := fun t => a.eval (ρ t) % 2^j) (fun t _ => Nat.and_two_pow_sub_one_eq_mod ..)] at H
    exact ⟨fun t ht => Nat.lt_of_le_of_lt (Nat.mod_le ..) (ha t ht), H⟩
  | mul a b swap how iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [G.ones, G.half] at H
    exact pmulS_sound ha hb H
  | div a b q swap how iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [G.ones, G.half] at H
    obtain ⟨hq, H⟩ := quotRem_sound ha hb H
    exact ⟨fun t ht => Nat.lt_of_le_of_lt (Nat.div_le_self ..) (ha t ht), hq ▸ H⟩
  | mod a b q swap how iha ihb =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := iha _ H; obtain ⟨hb, H⟩ := ihb _ H
    rw [G.ones, G.half] at H
    exact ⟨fun t ht => Nat.lt_of_le_of_lt (Nat.mod_le ..) (ha t ht), (quotRem_sound ha hb H).2⟩

/-- 0/1 lanes of a predicate -/
def bit (p : Prop) [Decidable p] : Nat := if p then 1 else 0

theorem bit_le (p : Prop) [Decidable p] : bit p ≤ 1 := by unfold bit; split <;> decide

theorem Cond.peval_sound (G : Good n ρ o h P) (c : Cond) : ∀ (k : Nat → Bool), c.peval o h P k = true →
    k (pack (fun t => bit (c.denote (ρ t))) n) = true := by
  induction c with
  | eq a b =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := a.peval_sound G _ H; obtain ⟨hb, H⟩ := b.peval_sound G _ H
    rw [share_eq, G.half, pack_le ha hb, pack_le hb ha,
      pack_and (fun t _ => by split <;> decide) (fun t _ => by split <;> decide)] at H
    rw [pack_congr (fun t _ => ?_)] at H
    · exact H
    simp only [bit, denote]
    split <;> split <;> split <;> first | rfl | omega
  | lt a b =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := a.peval_sound G _ H; obtain ⟨hb, H⟩ := b.peval_sound G _ H
    rw [share_eq, G.half, G.ones, pack_le ha hb, pack_sub (fun t _ => by split <;> decide)] at H
    rw [pack_congr (fun t _ => ?_)] at H
    · exact H
    simp only [bit, denote]
    split <;> split <;> omega
  | le a b =>
    intro k H; rw [peval] at H
    obtain ⟨ha, H⟩ := a.peval_sound G _ H; obtain ⟨hb, H⟩ := b.peval_sound G _ H
    rw [share_eq, G.half, pack_le hb ha] at H
    exact H
  | not c ih =>
    intro k H; rw [peval] at H
    replace H := ih _ H
    rw [share_eq, G.ones, pack_sub (fun t _ => bit_le _)] at H
    rw [pack_congr (fun t _ => ?_)] at H
    · exact H
    simp only [bit, denote]
    split <;> simp_all
  | and c d ihc ihd =>
    intro k H; rw [peval] at H
    replace H := ihd _ (ihc _ H)
    rw [share_eq, pack_and (fun t _ => Nat.lt_of_le_of_lt (bit_le _) (by decide))
      (fun t _ => Nat.lt_of_le_of_lt (bit_le _) (by decide))] at H
    rw [pack_congr (fun t _ => ?_)] at H
    · exact H
    simp only [bit, denote]
    split <;> split <;> simp_all
  | or c d ihc ihd =>
    intro k H; rw [peval] at H
    replace H := ihd _ (ihc _ H)
    rw [share_eq, G.ones, pack_sub (fun t _ => bit_le _), pack_sub (fun t _ => bit_le _),
      pack_and (fun t _ => Nat.lt_of_le_of_lt (Nat.sub_le ..) (by decide))
      (fun t _ => Nat.lt_of_le_of_lt (Nat.sub_le ..) (by decide)),
      pack_sub (fun t _ => Nat.le_trans Nat.and_le_left (Nat.sub_le ..))] at H
    rw [pack_congr (fun t _ => ?_)] at H
    · exact H
    simp only [bit, denote]
    split <;> split <;> simp_all

/-- `ν t` is the state after `ρ t`. -/
theorem Tree.check_sound {S : State} {r : Nat} {ν : Nat → State}
    (hS : ∀ i, S i = pack (fun t => ν t i) n) (hS' : ∀ i t, ν t i < 𝕎)
    (hr : ∀ i t, r ≤ i → ν t i = 0) (F : State → α) (T : Tree α) :
    ∀ {ρ : Nat → State} {P : State}, Good n ρ o h P → (∀ i t, r ≤ i → ρ t i = 0) →
      ∀ (μ : Nat → Nat), (∀ t, t < n → μ t ≤ 1) → T.check o h S r P (pack μ n) = true →
      ∀ t, t < n → μ t = 1 → T.denote F (ρ t) = F (ν t) := by
  induction T with
  | ret g =>
    intro ρ P G hρ μ hμ H t ht h1
    rw [check, Nat.beq_eq, ← pack_zero n] at H
    have := pack_inj (fun t ht => Nat.lt_of_le_of_lt (hμ t ht) (by decide)) (fun _ _ => by decide) H t ht
    omega
  | call es =>
    intro ρ P G hρ μ hμ H t ht h1
    rw [check, Bool.and_eq_true, Nat.ble_eq, share_eq, Nat.mul_comm, pack_mul, allB_iff] at H
    obtain ⟨hl, H⟩ := H
    have hM : ∀ t, t < n → 18446744073709551615 * μ t < 𝕎 := fun t ht => by have := hμ t ht; omega
    rw [denote]; congr 1; funext i
    by_cases hi : i < r
    · obtain ⟨hb, H⟩ := (es.getD i (.const 0)).peval_sound G _ (H i hi)
      rw [Nat.beq_eq, hS, pack_and (fun t ht => by have := hb t ht; omega) hM,
        pack_and (fun t _ => hS' i t) hM] at H
      have := pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_right (hM t ht))
        (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_right (hM t ht)) H t ht
      have hbt := hb t ht
      rw [h1, Nat.mul_one, and_full (by omega), and_full (hS' i t)] at this
      exact this
    · rw [hr i t (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  | ite c a b iha ihb =>
    intro ρ P G hρ μ hμ H t ht h1
    rw [check] at H
    replace H := c.peval_sound G _ H
    have e1 : ∀ t, t < n → μ t &&& bit (c.denote (ρ t)) ≤ μ t := fun t _ => Nat.and_le_left
    rw [share_eq, share_eq, Bool.and_eq_true,
      pack_and (fun t ht => Nat.lt_of_le_of_lt (hμ t ht) (by decide))
        (fun t _ => Nat.lt_of_le_of_lt (bit_le _) (by decide)), pack_sub e1] at H
    have ha := iha G hρ _ (fun t ht => Nat.le_trans (e1 t ht) (hμ t ht)) H.1 t ht
    have hb := ihb G hρ _ (fun t ht => Nat.le_trans (Nat.sub_le ..) (hμ t ht)) H.2 t ht
    rw [denote]
    simp only [h1, bit] at ha hb
    split
    · rename_i hc; exact ha (by simp [hc])
    · rename_i hc; exact hb (by simp [hc])
  | gate a iha =>
    intro ρ P G hρ μ hμ H t ht h1
    rw [check, share_eq, shareMap_eq, Nat.mul_comm, pack_mul] at H
    have hM : ∀ t, t < n → 18446744073709551615 * μ t < 𝕎 := fun t ht => by have := hμ t ht; omega
    let σ : Nat → State := fun t i => if i < r then ρ t i &&& 18446744073709551615 * μ t else 0
    have hσ : σ t = ρ t := by
      funext i
      show (if i < r then _ else _) = _
      split
      · rw [h1, Nat.mul_one, and_full (by have := G.bnd i t ht; omega)]
      · rw [hρ i t (by omega)]
    have G' : Good n σ o h (fun i => ((List.range r).map fun i => P i &&& pack (fun t => 18446744073709551615 * μ t) n).getD i 0) := by
      refine ⟨G.ones, G.half, fun i => ?_, fun i t ht => ?_⟩
      · by_cases hi : i < r
        · simp only [σ, hi, ite_true]
          rw [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hi]
          show P i &&& _ = _
          rw [G.regs, pack_and (fun t ht => by have := G.bnd i t ht; omega) hM]
        · simp only [σ, hi, ite_false, pack_zero]
          rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by simp; omega)]; rfl
      · show (if i < r then _ else _) < _
        split
        · exact Nat.lt_of_le_of_lt Nat.and_le_left (G.bnd i t ht)
        · decide
    have := iha G' (fun i t hi => ite_eq_right (by omega)) μ hμ H t ht h1
    rw [hσ] at this
    exact this

theorem Tree.outB_sound [DecidableEq α] (F : State → α) (s : State) (v : α) (T : Tree α) (H : T.outB s v = true) :
    T.denote F s = v := by
  induction T with
  | ret g => exact of_decide_eq_true H
  | call es => exact absurd H (by simp [outB])
  | ite c a b iha ihb =>
    rw [outB] at H; rw [denote]
    split
    · rename_i hc; rw [ite_eq_left hc] at H; exact iha H
    · rename_i hc; rw [ite_eq_right hc] at H; exact ihb H
  | gate a iha => exact iha H

theorem getD_map {f : Nat → Nat} (hf : f 0 = 0) (l : List Nat) (i : Nat) :
    (l.map f).getD i 0 = f (l.getD i 0) := by
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases l[i]? <;> simp [hf]

/-- An accepted trace leads from `s0` to `s1`, for every `F` that satisfies the code equation `hF`. -/
theorem trace_sound {F : State → α} (T : Tree α) (hF : ∀ s, F s = T.denote F s)
    (Rs s0 s1 : List Nat) (n : Nat) (H : traceCheck T Rs s0 s1 n = true) :
    F (fun i => s0.getD i 0) = F (fun i => s1.getD i 0) := by
  have h64 : ∀ R : Nat, R >>> 64 = R / 𝕎 := fun R => by
    rw [Nat.shiftRight_eq_div_pow]
  simp only [traceCheck, share_eq, shareMap_eq, Bool.and_eq_true, Nat.beq_eq, allB_iff, h64] at H
  rw [Nat.one_shiftLeft, ones_eq] at H
  obtain ⟨hlen, hlen1, hrange, hinit, hlast, hcheck⟩ := H
  have hW : 2^(64*n) = 𝕎^n := by rw [Nat.pow_mul]
  rw [hW] at hrange hcheck hlast
  let ρ : Nat → State := fun t i => lane (Rs.getD i 0) t
  have hz : ∀ i t, Rs.length ≤ i → ρ t i = 0 := by
    intro i t hi
    show lane (Rs.getD i 0) t = 0
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hi]; exact lane_zero_left t
  have hP : ∀ i, (Rs.map (fun R => R % 𝕎^n)).getD i 0 = pack (fun t => ρ t i) n := fun i => by
    rw [getD_map (f := fun R => R % 𝕎^n) (Nat.zero_mod _)]; exact (pack_lane _ n).symm
  have hh : pack (fun _ => 1) n * ℍ = pack (fun _ => ℍ) n := by rw [Nat.mul_comm, pack_const]
  have G : Good n ρ (pack (fun _ => 1) n) (pack (fun _ => 1) n * ℍ)
      (fun i => (Rs.map (fun R => R % 𝕎^n)).getD i 0) := by
    refine ⟨rfl, hh, hP, fun i t ht => ?_⟩
    by_cases hi : i < Rs.length
    · have := hrange i hi
      rw [hP, hh] at this
      exact lt_of_mask (fun t _ => lane_lt _ t) this t ht
    · rw [hz i t (by omega)]; decide
  have step := T.check_sound (S := fun i => (Rs.map (fun R => R / 𝕎 % 𝕎^n)).getD i 0) (r := Rs.length)
    (ν := fun t => ρ (t+1)) (fun i => by rw [getD_map (by simp)]; exact (pack_lane_succ _ n).symm)
    (fun i t => lane_lt _ _) (fun i t => hz i (t+1)) F G hz (fun _ => 1) (fun _ _ => Nat.le_refl 1) hcheck
  have run : ∀ t, t ≤ n → F (ρ 0) = F (ρ t) := by
    intro t; induction t with
    | zero => exact fun _ => rfl
    | succ t ih => exact fun ht => (ih (by omega)).trans ((hF _).trans (step t (by omega) rfl))
  have h0 : ρ 0 = fun i => s0.getD i 0 := by
    funext i
    by_cases hi : i < Rs.length
    · rw [← hinit i hi]; simp [ρ, lane]
    · rw [hz i 0 (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  have hl : ρ n = fun i => s1.getD i 0 := by
    funext i
    by_cases hi : i < Rs.length
    · rw [← hlast i hi]; rfl
    · rw [hz i n (by omega), List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
  rw [← h0, run n (Nat.le_refl n), hl]

/-- the value of `F` at a state where it does not loop -/
theorem result_sound [DecidableEq α] {F : State → α} (T : Tree α) (hF : ∀ s, F s = T.denote F s)
    (s : List Nat) (v : α) (H : T.outB (fun i => s.getD i 0) v = true) : F (fun i => s.getD i 0) = v :=
  (hF _).trans (T.outB_sound F _ v H)

end Tally
