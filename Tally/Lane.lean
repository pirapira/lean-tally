/-!
# Packed lanes

`pack v f n` stores `f 0, …, f (n-1)` in one number, `v+1` bits per lane, lane 0 lowest.
Values are kept below `2^v`, so lane-wise operations cannot carry into the next lane.
-/
namespace Tally

def pack (v : Nat) (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => f 0 + 2^(v+1) * pack v (fun t => f (t+1)) n

variable {v n : Nat}

theorem half_pos (v : Nat) : 0 < 2^v := Nat.two_pow_pos v
theorem width_eq (v : Nat) : 2^(v+1) = 2 * 2^v := by rw [Nat.pow_succ, Nat.mul_comm]

theorem pack_congr {f g : Nat → Nat} (h : ∀ t, t < n → f t = g t) : pack v f n = pack v g n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack, pack, h 0 (by omega), ih (fun t ht => h (t+1) (by omega))]

theorem pack_add (f g : Nat → Nat) (n : Nat) : pack v f n + pack v g n = pack v (fun t => f t + g t) n := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => rw [pack, pack, pack, ← ih, Nat.mul_add]; omega

theorem pack_mul (c : Nat) (f : Nat → Nat) (n : Nat) : c * pack v f n = pack v (fun t => c * f t) n := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => rw [pack, pack, ← ih, Nat.mul_add, Nat.mul_left_comm]

theorem pack_const (c n : Nat) : c * pack v (fun _ => 1) n = pack v (fun _ => c) n := by
  rw [pack_mul]; simp

theorem pack_sub {f g : Nat → Nat} (h : ∀ t, t < n → g t ≤ f t) :
    pack v f n - pack v g n = pack v (fun t => f t - g t) n := by
  have : pack v (fun t => f t - g t) n + pack v g n = pack v f n := by
    rw [pack_add]; exact pack_congr fun t ht => Nat.sub_add_cancel (h t ht)
  omega

theorem pack_div {f : Nat → Nat} {c : Nat} (hc : 0 < c) : pack v (fun t => c * f t) n / c = pack v f n := by
  rw [← pack_mul, Nat.mul_div_cancel_left _ hc]

theorem pack_zero (n : Nat) : pack v (fun _ => 0) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [pack, ih, Nat.mul_zero]

private theorem mod_lane {a x W : Nat} (ha : a < W) : (a + W * x) % W = a := by
  rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha]
private theorem div_lane {a x W : Nat} (ha : a < W) : (a + W * x) / W = x := by
  rw [Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, Nat.zero_add]

/-- A bitwise operation acts on each lane separately. -/
theorem pack_bitwise {op : Nat → Nat → Nat} (h0 : op 0 0 = 0)
    (hmod : ∀ {a b k : Nat}, op a b % 2^k = op (a % 2^k) (b % 2^k))
    (hdiv : ∀ {a b k : Nat}, op a b / 2^k = op (a / 2^k) (b / 2^k)) {f g : Nat → Nat}
    (hf : ∀ t, t < n → f t < 2^(v+1)) (hg : ∀ t, t < n → g t < 2^(v+1)) :
    op (pack v f n) (pack v g n) = pack v (fun t => op (f t) (g t)) n := by
  induction n generalizing f g with
  | zero => exact h0
  | succ n ih =>
    rw [pack, pack, pack, ← ih (fun t ht => hf (t+1) (by omega)) (fun t ht => hg (t+1) (by omega))]
    have hf := hf 0 (by omega); have hg := hg 0 (by omega)
    rw [← Nat.div_add_mod (op _ _) (2^(v+1)), hmod, hdiv, mod_lane hf, mod_lane hg, div_lane hf, div_lane hg, Nat.add_comm]

theorem pack_and {f g : Nat → Nat} (hf : ∀ t, t < n → f t < 2^(v+1)) (hg : ∀ t, t < n → g t < 2^(v+1)) :
    pack v f n &&& pack v g n = pack v (fun t => f t &&& g t) n :=
  pack_bitwise (op := (· &&& ·)) rfl Nat.and_mod_two_pow Nat.and_div_two_pow hf hg
theorem pack_or {f g : Nat → Nat} (hf : ∀ t, t < n → f t < 2^(v+1)) (hg : ∀ t, t < n → g t < 2^(v+1)) :
    pack v f n ||| pack v g n = pack v (fun t => f t ||| g t) n :=
  pack_bitwise (op := (· ||| ·)) rfl Nat.or_mod_two_pow Nat.or_div_two_pow hf hg
theorem pack_xor {f g : Nat → Nat} (hf : ∀ t, t < n → f t < 2^(v+1)) (hg : ∀ t, t < n → g t < 2^(v+1)) :
    pack v f n ^^^ pack v g n = pack v (fun t => f t ^^^ g t) n :=
  pack_bitwise (op := (· ^^^ ·)) rfl Nat.xor_mod_two_pow Nat.xor_div_two_pow hf hg

theorem pack_inj {f g : Nat → Nat} (hf : ∀ t, t < n → f t < 2^(v+1)) (hg : ∀ t, t < n → g t < 2^(v+1))
    (h : pack v f n = pack v g n) : ∀ t, t < n → f t = g t := by
  induction n generalizing f g with
  | zero => intro t ht; omega
  | succ n ih =>
    have h0 := hf 0 (by omega); have h0' := hg 0 (by omega)
    rw [pack, pack] at h
    intro t ht
    cases t with
    | zero => have := congrArg (· % 2^(v+1)) h; simpa only [mod_lane h0, mod_lane h0'] using this
    | succ t =>
      have := congrArg (· / 2^(v+1)) h
      simp only [div_lane h0, div_lane h0'] at this
      exact ih (fun t ht => hf (t+1) (by omega)) (fun t ht => hg (t+1) (by omega)) this t (by omega)

theorem pack_lt {f : Nat → Nat} (hf : ∀ t, t < n → f t < 2^(v+1)) : pack v f n < 2^((v+1)*n) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih =>
    have h1 := ih (f := fun t => f (t+1)) (fun t ht => hf (t+1) (by omega))
    have h2 := hf 0 (by omega)
    rw [pack, Nat.mul_succ, Nat.pow_add 2 ((v+1)*n), Nat.mul_comm (2^((v+1)*n))]
    calc _ < 2^(v+1) + 2^(v+1) * pack v (fun t => f (t+1)) n := by omega
      _ = 2^(v+1) * (pack v (fun t => f (t+1)) n + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ _ := Nat.mul_le_mul_left _ h1

/-! ### Lanes of an arbitrary number -/

def lane (v X t : Nat) : Nat := X / 2^((v+1)*t) % 2^(v+1)

theorem lane_lt (X t : Nat) : lane v X t < 2^(v+1) := Nat.mod_lt _ (half_pos _)
theorem lane_zero_left (t : Nat) : lane v 0 t = 0 := by simp [lane]
theorem lane_zero (X : Nat) : lane v X 0 = X % 2^(v+1) := by simp [lane]
theorem lane_shr (X s t : Nat) : lane v (X >>> ((v+1)*s)) t = lane v X (t+s) := by
  rw [lane, lane, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← Nat.pow_add, ← Nat.mul_add, Nat.add_comm s]
theorem lane_div (X t : Nat) : lane v (X / 2^(v+1)) t = lane v X (t+1) := by
  have := lane_shr (v := v) X 1 t
  rwa [Nat.mul_one, Nat.shiftRight_eq_div_pow] at this
theorem lane_and (X Y t : Nat) : lane v (X &&& Y) t = lane v X t &&& lane v Y t := by
  rw [lane, Nat.and_div_two_pow, Nat.and_mod_two_pow]; rfl
theorem lane_xor (X Y t : Nat) : lane v (X ^^^ Y) t = lane v X t ^^^ lane v Y t := by
  rw [lane, Nat.xor_div_two_pow, Nat.xor_mod_two_pow]; rfl
theorem lane_shl (X s t : Nat) : lane v (X <<< ((v+1)*s)) t = if t < s then 0 else lane v X (t-s) := by
  rw [lane, Nat.shiftLeft_eq]
  split
  · rename_i h
    have e : (v+1)*s = (v+1)*t + ((v+1)*1 + (v+1)*(s-t-1)) := by
      rw [← Nat.mul_add, ← Nat.mul_add]; congr 1; omega
    rw [e, Nat.mul_one, Nat.pow_add, Nat.mul_left_comm, Nat.mul_div_cancel_left _ (half_pos _), Nat.pow_add, Nat.mul_left_comm, Nat.mul_mod_right]
  · rename_i h
    have e : (v+1)*t = (v+1)*s + (v+1)*(t-s) := by rw [← Nat.mul_add]; congr 1; omega
    rw [e, Nat.pow_add, ← Nat.div_div_eq_div_mul, Nat.mul_div_cancel _ (half_pos _)]; rfl

theorem pack_lane (X n : Nat) : pack v (lane v X) n = X % 2^((v+1)*n) := by
  induction n generalizing X with
  | zero => simp [pack, Nat.mod_one]
  | succ n ih =>
    rw [pack, pack_congr (fun t _ => (lane_div X t).symm), ih, Nat.mul_succ, Nat.pow_add 2 ((v+1)*n), Nat.mul_comm (2^((v+1)*n)), Nat.mod_mul, lane_zero]

theorem lane_pack {f : Nat → Nat} (hf : ∀ t, t < n → f t < 2^(v+1)) (t : Nat) :
    lane v (pack v f n) t = if t < n then f t else 0 := by
  split
  · rename_i ht
    have h := pack_lane (v := v) (pack v f n) n
    rw [Nat.mod_eq_of_lt (pack_lt hf)] at h
    exact pack_inj (fun t _ => lane_lt _ t) hf h t ht
  · rename_i ht
    rw [lane, Nat.div_eq_of_lt (Nat.lt_of_lt_of_le (pack_lt hf) (Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ (by omega)))), Nat.zero_mod]

/-- how the kernel computes `pack v (fun _ => 1) n` -/
theorem ones_eq (n : Nat) : (2^((v+1)*n) - 1) / (2^(v+1) - 1) = pack v (fun _ => 1) n := by
  have hW : 2^(v+1) - 1 + 1 = 2^(v+1) := Nat.sub_add_cancel (half_pos _)
  have h : (2^(v+1) - 1) * pack v (fun _ => 1) n + 1 = 2^((v+1)*n) := by
    induction n with
    | zero => simp [pack]
    | succ n ih =>
      rw [pack, Nat.mul_succ, Nat.pow_add 2 ((v+1)*n), ← ih]
      generalize pack v (fun _ => 1) n = p at *
      generalize 2^(v+1) = W at *
      obtain ⟨k, rfl⟩ : ∃ k, W = k + 1 := ⟨W - 1, hW.symm⟩
      simp only [Nat.add_sub_cancel, Nat.mul_add, Nat.add_mul, Nat.mul_one, Nat.one_mul, Nat.mul_assoc, Nat.mul_comm p]
      omega
  rw [← h, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by have := width_eq v; have := half_pos v; omega)]

/-! ### Single-lane facts -/

theorem and_half {x : Nat} (hx : x < 2^(v+1)) : x &&& 2^v = if 2^v ≤ x then 2^v else 0 := by
  have h1 := Nat.and_mod_two_pow (a := x) (b := 2^v) (n := v)
  have h2 := Nat.and_div_two_pow (a := x) (b := 2^v) (n := v)
  have h3 := Nat.div_add_mod (x &&& 2^v) (2^v)
  rw [Nat.mod_self, Nat.and_zero] at h1
  rw [Nat.div_self (half_pos v), Nat.and_one_is_mod] at h2
  rw [h1, h2, Nat.add_zero] at h3
  rw [← h3]
  have := width_eq v
  split
  · rename_i h
    rw [show x / 2^v = 1 from Nat.div_eq_of_lt_le (by omega) (by omega)]; simp
  · rename_i h
    rw [Nat.div_eq_of_lt (by omega)]; simp

theorem and_full {x : Nat} (hx : x < 2^(v+1)) : x &&& (2^(v+1) - 1) = x := by
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hx]

/-- the range check: no lane reaches `2^v` -/
theorem lt_of_mask {f : Nat → Nat} (hf : ∀ t, t < n → f t < 2^(v+1))
    (h : pack v f n &&& pack v (fun _ => 2^v) n = 0) : ∀ t, t < n → f t < 2^v := by
  intro t ht
  have hw := width_eq v; have hp := half_pos v
  rw [pack_and hf (fun _ _ => by omega), ← pack_zero (v := v) n] at h
  have : f t &&& 2^v = 0 :=
    pack_inj (fun t ht => Nat.lt_of_le_of_lt Nat.and_le_left (hf t ht)) (fun _ _ => by omega) h t ht
  rw [and_half (hf t ht)] at this
  split at this <;> omega

/-- lane-wise `g ≤ f`, as 0/1 lanes -/
theorem pack_le {f g : Nat → Nat} (hf : ∀ t, t < n → f t < 2^v) (hg : ∀ t, t < n → g t ≤ 2^v) :
    ((pack v f n + pack v (fun _ => 2^v) n - pack v g n) &&& pack v (fun _ => 2^v) n) >>> v
      = pack v (fun t => if g t ≤ f t then 1 else 0) n := by
  have hw := width_eq v; have hp := half_pos v
  rw [Nat.shiftRight_eq_div_pow, pack_add, pack_sub (fun t ht => by have := hg t ht; omega),
    pack_and (fun t ht => by have := hf t ht; omega) (fun _ _ => by omega),
    pack_congr (g := fun t => 2^v * if g t ≤ f t then 1 else 0) ?_, pack_div hp]
  intro t ht
  have h1 := hf t ht; have h2 := hg t ht
  rw [and_half (by omega)]
  split <;> split <;> omega

end Tally
