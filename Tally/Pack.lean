/-!
# Packed lanes

`pack f n` stores `f 0, …, f (n-1)` in one number, 64 bits per lane, lane 0 lowest.
Lane values are kept below `2^63`, so lane-wise operations cannot carry into the next lane.
-/
namespace Tally

/-- `2^64`, the lane base -/
scoped notation "𝕎" => (18446744073709551616 : Nat)
/-- `2^63`, the bound on lane values -/
scoped notation "ℍ" => (9223372036854775808 : Nat)

def pack (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0 + 𝕎 * pack (fun t => f (t+1)) n

theorem pack_congr {f g : Nat → Nat} {n : Nat} (h : ∀ t, t < n → f t = g t) : pack f n = pack g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack, pack, h 0 (by omega), ih (fun t ht => h (t+1) (by omega))]

theorem pack_add (f g : Nat → Nat) (n : Nat) : pack f n + pack g n = pack (fun t => f t + g t) n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack, pack, pack, ← ih]; omega

theorem pack_mul (c : Nat) (f : Nat → Nat) (n : Nat) : c * pack f n = pack (fun t => c * f t) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [pack, pack, ← ih, Nat.mul_add, Nat.mul_left_comm]

theorem pack_sub {f g : Nat → Nat} {n : Nat} (h : ∀ t, t < n → g t ≤ f t) :
    pack f n - pack g n = pack (fun t => f t - g t) n := by
  have : pack (fun t => f t - g t) n + pack g n = pack f n := by
    rw [pack_add]; exact pack_congr fun t ht => Nat.sub_add_cancel (h t ht)
  omega

theorem pack_div {f : Nat → Nat} {n c : Nat} (hc : 0 < c) :
    pack (fun t => c * f t) n / c = pack f n := by
  rw [← pack_mul, Nat.mul_div_cancel_left _ hc]

private theorem ext_dm {p q : Nat} (h1 : p % 𝕎 = q % 𝕎) (h2 : p / 𝕎 = q / 𝕎) : p = q := by omega

private theorem and_split {a b : Nat} (x y : Nat) (ha : a < 𝕎) (hb : b < 𝕎) :
    (a + 𝕎 * x) &&& (b + 𝕎 * y) = (a &&& b) + 𝕎 * (x &&& y) := by
  have hab : a &&& b < 𝕎 := Nat.lt_of_le_of_lt Nat.and_le_left ha
  have h1 := Nat.and_mod_two_pow (a := a + 𝕎 * x) (b := b + 𝕎 * y) (n := 64)
  have h2 := Nat.and_div_two_pow (a := a + 𝕎 * x) (b := b + 𝕎 * y) (n := 64)
  simp only [Nat.reducePow] at h1 h2
  rw [show (a + 𝕎 * x) % 𝕎 = a by omega, show (b + 𝕎 * y) % 𝕎 = b by omega] at h1
  rw [show (a + 𝕎 * x) / 𝕎 = x by omega, show (b + 𝕎 * y) / 𝕎 = y by omega] at h2
  apply ext_dm
  · rw [h1]; omega
  · rw [h2]; omega

theorem pack_and {f g : Nat → Nat} {n : Nat} (hf : ∀ t, t < n → f t < 𝕎) (hg : ∀ t, t < n → g t < 𝕎) :
    pack f n &&& pack g n = pack (fun t => f t &&& g t) n := by
  induction n generalizing f g with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, pack, pack, and_split _ _ (hf 0 (by omega)) (hg 0 (by omega)),
      ih (fun t ht => hf (t+1) (by omega)) (fun t ht => hg (t+1) (by omega))]

theorem pack_inj {f g : Nat → Nat} {n : Nat} (hf : ∀ t, t < n → f t < 𝕎) (hg : ∀ t, t < n → g t < 𝕎)
    (h : pack f n = pack g n) : ∀ t, t < n → f t = g t := by
  induction n generalizing f g with
  | zero => intro t ht; omega
  | succ n ih =>
    have h0 := hf 0 (by omega); have h0' := hg 0 (by omega)
    rw [pack, pack] at h
    have e : pack (fun t => f (t+1)) n = pack (fun t => g (t+1)) n := by omega
    intro t ht
    cases t with
    | zero => omega
    | succ t => exact ih (fun t ht => hf (t+1) (by omega)) (fun t ht => hg (t+1) (by omega)) e t (by omega)

theorem pack_zero (n : Nat) : pack (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, ih]

/-! ### Lanes of an arbitrary number -/

def lane (X t : Nat) : Nat := X / 𝕎^t % 𝕎

theorem lane_lt (X t : Nat) : lane X t < 𝕎 := Nat.mod_lt _ (by decide)

theorem lane_zero_left (t : Nat) : lane 0 t = 0 := by simp [lane]

theorem lane_succ (X t : Nat) : lane X (t+1) = lane (X / 𝕎) t := by
  rw [lane, lane, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

theorem pack_lane (X n : Nat) : pack (lane X) n = X % 𝕎^n := by
  induction n generalizing X with
  | zero => rw [pack, Nat.pow_zero, Nat.mod_one]
  | succ n ih =>
    rw [pack, pack_congr (fun t _ => lane_succ X t), ih, Nat.pow_succ, Nat.mul_comm (𝕎^n), Nat.mod_mul]
    simp [lane]

theorem pack_lt {f : Nat → Nat} {n : Nat} (hf : ∀ t, t < n → f t < 𝕎) : pack f n < 𝕎^n := by
  induction n generalizing f with
  | zero => rw [pack, Nat.pow_zero]; decide
  | succ n ih =>
    have := ih (f := fun t => f (t+1)) (fun t ht => hf (t+1) (by omega))
    have := hf 0 (by omega)
    rw [pack, Nat.pow_succ]; omega

theorem pack_lane_succ (X n : Nat) : pack (fun t => lane X (t+1)) n = X / 𝕎 % 𝕎^n := by
  rw [pack_congr (fun t _ => lane_succ X t), pack_lane]

/-- how the kernel computes `pack (fun _ => 1) n` -/
theorem ones_eq (n : Nat) : (2^(64*n) - 1) / 18446744073709551615 = pack (fun _ => 1) n := by
  have h : 18446744073709551615 * pack (fun _ => 1) n + 1 = 𝕎^n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [pack, Nat.pow_succ, ← ih]; omega
  rw [Nat.pow_mul, show (2:Nat)^64 = 𝕎 from by simp only [Nat.reducePow], ← h, Nat.add_sub_cancel,
    Nat.mul_div_cancel_left _ (by decide)]

/-! ### Single-lane facts -/

theorem and_half {x : Nat} (hx : x < 𝕎) : x &&& ℍ = if ℍ ≤ x then ℍ else 0 := by
  have h1 := Nat.and_mod_two_pow (a := x) (b := ℍ) (n := 63)
  have h2 := Nat.and_div_two_pow (a := x) (b := ℍ) (n := 63)
  simp only [Nat.reducePow, Nat.reduceMod, Nat.reduceDiv, Nat.and_zero, Nat.and_one_is_mod] at h1 h2
  split <;> omega

theorem and_low (x : Nat) : x &&& 9223372036854775807 = x % ℍ := by
  have := Nat.and_two_pow_sub_one_eq_mod x 63
  simpa only [Nat.reducePow, Nat.reduceSub] using this

theorem and_full {x : Nat} (hx : x < 𝕎) : x &&& 18446744073709551615 = x := by
  have := Nat.and_two_pow_sub_one_eq_mod x 64
  simp only [Nat.reducePow, Nat.reduceSub] at this
  rw [this]; omega

/-- the range check: no lane reaches `2^63` -/
theorem lt_of_mask {f : Nat → Nat} {n : Nat} (hf : ∀ t, t < n → f t < 𝕎)
    (h : pack f n &&& pack (fun _ => ℍ) n = 0) : ∀ t, t < n → f t < ℍ := by
  intro t ht
  rw [pack_and hf (fun _ _ => by decide), ← pack_zero n] at h
  have : f t &&& ℍ = 0 :=
    pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_left (hf t ht)) (fun _ _ => by decide) h t ht
  rw [and_half (hf t ht)] at this
  split at this <;> omega

/-- lane-wise `g ≤ f`, as 0/1 lanes -/
theorem pack_le {f g : Nat → Nat} {n : Nat} (hf : ∀ t, t < n → f t < ℍ) (hg : ∀ t, t < n → g t < ℍ) :
    ((pack f n + pack (fun _ => ℍ) n - pack g n) &&& pack (fun _ => ℍ) n) >>> 63
      = pack (fun t => if g t ≤ f t then 1 else 0) n := by
  rw [Nat.shiftRight_eq_div_pow, show (2:Nat)^63 = ℍ from by simp only [Nat.reducePow], pack_add, pack_sub (fun t ht => by have := hg t ht; omega),
    pack_and (fun t ht => by have := hf t ht; omega) (fun _ _ => by decide),
    pack_congr (g := fun t => ℍ * if g t ≤ f t then 1 else 0) ?_, pack_div (by decide)]
  intro t ht
  have h1 := hf t ht; have h2 := hg t ht
  rw [and_half (by omega)]
  split <;> split <;> omega

end Tally
