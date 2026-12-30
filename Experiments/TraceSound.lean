import Experiments.Base
open Lean
set_option autoImplicit false
def sum (b a : Nat) : Nat := if b = 0 then a else sum (b-1) (a+b)
def onesR (W : Nat) : Nat → Nat | 0 => 0 | n+1 => 1 + W * onesR W n
/-- trace relation in div/mod form, `n+1` rows, base W, no digit reaches W/2 -/
def Good (W : Nat) : Nat → Nat → Nat → Prop
  | 0, _, _ => True
  | n+1, A, B => A % W + B % W < W ∧ A / W % W + 1 < W ∧ B / W % W + 1 < W ∧ Good W n (A / W) (B / W)
theorem sum_of_trace {W : Nat} (hW : 0 < W) : ∀ (n A B : Nat), Good W n A B →
    (A + B) % W^n = A / W % W^n → (B / W + onesR W n) % W^n = B % W^n → B / W^n = 0 →
    sum (B % W) (A % W) = A / W^n % W := by
  intro n; induction n with
  | zero => intro A B _ _ _ h; simp at h; subst h; simp [sum]
  | succ n ih =>
    intro A B ⟨h1, _, h3, hg⟩ ha hb he
    have ha' := congrArg (· % W) ha; have hb' := congrArg (· % W) hb
    simp only [Nat.pow_succ, Nat.mod_mul_left_mod] at ha' hb'
    have ha'' := congrArg (· / W) ha; have hb'' := congrArg (· / W) hb
    rw [show W^(n+1) = W * W^n by rw [Nat.pow_succ, Nat.mul_comm]] at ha'' hb''
    simp only [Nat.mod_mul_right_div_self] at ha'' hb''
    have e1 : (A + B) % W = A % W + B % W := by rw [Nat.add_mod, Nat.mod_eq_of_lt h1]
    have e2 : (A + B) / W = A / W + B / W := by rw [Nat.add_div hW, ite_eq_right (by omega)]; rfl
    have o1 : (B / W + onesR W (n+1)) % W = B / W % W + 1 := by
      simp only [onesR]; rw [← Nat.add_assoc, Nat.add_mul_mod_self_left, Nat.add_mod, Nat.mod_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt h3]
    have o2 : (B / W + onesR W (n+1)) / W = B / W / W + onesR W n := by
      simp only [onesR]; rw [← Nat.add_assoc, Nat.add_mul_div_left _ _ hW, Nat.add_div hW, Nat.div_eq_of_lt (a := 1) (by omega), Nat.mod_eq_of_lt (a := 1) (by omega), ite_eq_right (by omega)]; simp
    rw [e1] at ha'; rw [o1] at hb'; rw [e2] at ha''; rw [o2] at hb''
    have := ih (A / W) (B / W) hg ha'' hb'' (by rw [Nat.div_div_eq_div_mul, Nat.mul_comm, ← Nat.pow_succ]; exact he)
    rw [sum, ite_eq_right (by omega), show B % W - 1 = B / W % W by omega, ha', this, Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]

abbrev W : Nat := 2^64
theorem onesR_mul (n : Nat) : (W - 1) * onesR W n + 1 = W^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [onesR, Nat.pow_succ, ← ih]; simp only [W]; omega
theorem onesR_eq (n : Nat) : (1 <<< (64*n) - 1) / (W - 1) = onesR W n := by
  rw [Nat.one_shiftLeft, Nat.pow_mul, show (2^64)^n = W^n from rfl, ← onesR_mul n, Nat.add_sub_cancel, Nat.mul_div_cancel_left _ (by decide)]
theorem mask_step {A n : Nat} (h : A &&& (onesR W (n+1) * 2^63) = 0) :
    A % W < 2^63 ∧ (A / W) &&& (onesR W n * 2^63) = 0 := by
  have hm := congrArg (· % 2^64) h; have hd := congrArg (· / 2^64) h
  simp only [Nat.and_mod_two_pow, Nat.and_div_two_pow] at hm hd
  rw [show onesR W (n+1) * 2^63 % 2^64 = 2^63 by simp only [onesR, W]; omega] at hm
  rw [show onesR W (n+1) * 2^63 / 2^64 = onesR W n * 2^63 by simp only [onesR, W]; omega] at hd
  refine ⟨?_, by simpa using hd⟩
  have : (A % 2^64).testBit 63 = false := by
    have t : ((A % 2^64) &&& 2^63).testBit 63 = (0 % 2^64).testBit 63 := by rw [hm]
    rw [Nat.testBit_and, Nat.testBit_two_pow_self, Bool.and_true] at t
    rw [t]; simp
  rw [Nat.testBit_eq_decide_div_mod_eq] at this
  simp only [decide_eq_false_iff_not] at this
  simp only [W]; omega
theorem good_of_mask : ∀ (n A B : Nat), A &&& (onesR W (n+1) * 2^63) = 0 → B &&& (onesR W (n+1) * 2^63) = 0 → Good W n A B := by
  intro n; induction n with
  | zero => intros; trivial
  | succ n ih =>
    intro A B ha hb
    have ⟨a1, a2⟩ := mask_step ha; have ⟨b1, b2⟩ := mask_step hb
    have a3 := (mask_step a2).1; have b3 := (mask_step b2).1
    simp only [W] at a1 b1 a3 b3
    exact ⟨by simp only [W]; omega, by simp only [W]; omega, by simp only [W]; omega, ih _ _ a2 b2⟩

/-- the bignum checker, `n` steps -/
noncomputable def chk (n b0 a0 r A B : Nat) : Bool :=
  forceN ((1 <<< (64*(n+1)) - 1) / (W - 1)) fun ones => forceN (ones * 2^63) fun H =>
  forceN ((1 <<< (64*n) - 1) / (W - 1)) fun ones' => forceN (W^n) fun M =>
  forceN (A / W) fun A' => forceN (B / W) fun B' =>
  and (Nat.beq (A &&& H) 0) <| and (Nat.beq (B &&& H) 0) <|
  and (Nat.beq ((A + B) % M) (A' % M)) <| and (Nat.beq ((B' + ones') % M) (B % M)) <|
  and (Nat.beq (A % W) a0) <| and (Nat.beq (B % W) b0) <|
  and (Nat.beq (B / M) 0) (Nat.beq (A / M % W) r)
theorem sum_of_chk {n b0 a0 r : Nat} (A B : Nat) (h : chk n b0 a0 r A B = true) : sum b0 a0 = r := by
  unfold chk at h
  simp only [forceN_eq] at h
  obtain ⟨h1, h⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨h2, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h3, h⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨h4, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h5, h⟩ := Bool.and_eq_true_iff.mp h; obtain ⟨h6, h⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨h7, h8⟩ := Bool.and_eq_true_iff.mp h
  replace h1 := Nat.eq_of_beq_eq_true h1; replace h2 := Nat.eq_of_beq_eq_true h2
  replace h3 := Nat.eq_of_beq_eq_true h3; replace h4 := Nat.eq_of_beq_eq_true h4
  replace h5 := Nat.eq_of_beq_eq_true h5; replace h6 := Nat.eq_of_beq_eq_true h6
  replace h7 := Nat.eq_of_beq_eq_true h7; replace h8 := Nat.eq_of_beq_eq_true h8
  replace h1 := (congrArg (fun o => A &&& (o * 2^63)) (onesR_eq (n+1))).symm.trans h1
  replace h2 := (congrArg (fun o => B &&& (o * 2^63)) (onesR_eq (n+1))).symm.trans h2
  replace h4 := (congrArg (fun o => (B / W + o) % W^n) (onesR_eq n)).symm.trans h4
  subst h5 h6 h8
  exact sum_of_trace (Nat.two_pow_pos 64) n A B (good_of_mask n A B h1 h2) h3 h4 h7
#print axioms sum_of_chk
