import Tally.Code

/-!
# The vocabulary of compiled programs

The front end rewrites every program to arithmetic on `Nat` registers. This file has the operations that
`Exp` can express, the decoders that turn registers back into data, and the lemmas that generated proofs use.
A condition is represented by a number, which is odd if the condition holds.
-/
namespace Tally

def leN (a b : Nat) : Nat := if a ≤ b then 1 else 0
def eqN (a b : Nat) : Nat := if a = b then 1 else 0
def selN (c a b : Nat) : Nat := if c % 2 = 1 then a else b

/-- a `Bool` from its register -/
def bit (r : Nat) : Bool := Nat.beq (r % 2) 1

/-- a value of a type with several constructors, from its registers -/
def dec {T : Type} (d : List Nat → T) (r : List Nat) : T := d r

/-- a value of a recursive type, from its code. `hd` decodes the heap. -/
def ptr {D T : Type} (p : D → T) (hd : Nat → D) (c : Nat) : T := p (hd c)

/-- `a` for tag `i`, else `b` -/
def tagIte {T : Type} (t i : Nat) (a b : T) : T := bif Nat.beq t i then a else b

theorem tagIte_eq {T : Type} {t i : Nat} (a b : T) (h : t = i) : tagIte t i a b = a := by
  subst h; simp [tagIte]
theorem tagIte_ne {T : Type} {t i : Nat} (a b : T) (h : ¬ t = i) : tagIte t i a b = b := by
  have : Nat.beq t i = false := by cases e : Nat.beq t i with | false => rfl | true => exact absurd (Nat.eq_of_beq_eq_true e) h
  simp [tagIte, this]

/-! ## Conditions -/

theorem odd_ite {p : Prop} [Decidable p] : p ↔ (if p then 1 else 0) % 2 = 1 := by
  by_cases h : p <;> simp [h]

theorem le_iff (a b : Nat) : a ≤ b ↔ leN a b % 2 = 1 := odd_ite
theorem lt_iff (a b : Nat) : a < b ↔ leN (a+1) b % 2 = 1 := odd_ite
theorem ge_iff (a b : Nat) : a ≥ b ↔ leN b a % 2 = 1 := odd_ite
theorem gt_iff (a b : Nat) : a > b ↔ leN (b+1) a % 2 = 1 := odd_ite
theorem eq_iff (a b : Nat) : a = b ↔ eqN a b % 2 = 1 := odd_ite
theorem true_iff' : True ↔ 1 % 2 = 1 := by decide
theorem false_iff' : False ↔ 0 % 2 = 1 := by decide
theorem iff_of_true' {p : Prop} (h : p) : p ↔ 1 % 2 = 1 := ⟨fun _ => rfl, fun _ => h⟩
theorem iff_of_false' {p : Prop} (h : ¬ p) : p ↔ 0 % 2 = 1 := ⟨fun x => absurd x h, fun x => absurd x (by decide)⟩

theorem xor_one (r : Nat) : (r ^^^ 1) % 2 = 1 ↔ ¬ r % 2 = 1 := by
  rw [Nat.xor_mod_two_eq_one]; omega
theorem and_odd (r s : Nat) : (r &&& s) % 2 = 1 ↔ r % 2 = 1 ∧ s % 2 = 1 := Nat.and_mod_two_eq_one
theorem or_odd (r s : Nat) : (r ||| s) % 2 = 1 ↔ r % 2 = 1 ∨ s % 2 = 1 := Nat.or_mod_two_eq_one

theorem not_iff' {p : Prop} {r : Nat} (h : p ↔ r % 2 = 1) : ¬ p ↔ (r ^^^ 1) % 2 = 1 := by rw [xor_one, h]
theorem ne_iff' {α : Type} {a b : α} {r : Nat} (h : a = b ↔ r % 2 = 1) : a ≠ b ↔ (r ^^^ 1) % 2 = 1 := not_iff' h
theorem and_iff' {p q : Prop} {r s : Nat} (h : p ↔ r % 2 = 1) (h' : q ↔ s % 2 = 1) : p ∧ q ↔ (r &&& s) % 2 = 1 := by rw [and_odd, h, h']
theorem or_iff' {p q : Prop} {r s : Nat} (h : p ↔ r % 2 = 1) (h' : q ↔ s % 2 = 1) : p ∨ q ↔ (r ||| s) % 2 = 1 := by rw [or_odd, h, h']
theorem iff_iff' {p q : Prop} {r s : Nat} (h : p ↔ r % 2 = 1) (h' : q ↔ s % 2 = 1) : (p ↔ q) ↔ ((r ^^^ s) ^^^ 1) % 2 = 1 := by
  rw [xor_one, Nat.xor_mod_two_eq_one, h, h']
  by_cases h1 : r % 2 = 1 <;> by_cases h2 : s % 2 = 1 <;> simp [h1, h2]
theorem imp_iff' {p q : Prop} {r s : Nat} (h : p ↔ r % 2 = 1) (h' : q ↔ s % 2 = 1) : (p → q) ↔ ((r ^^^ 1) ||| s) % 2 = 1 := by
  rw [or_odd, xor_one, h, h']
  by_cases h1 : r % 2 = 1 <;> by_cases h2 : s % 2 = 1 <;> simp [h1, h2]

/-- for conditions that must not be evaluated both -/
theorem and_iff_right' {p q : Prop} (h : p) : (p ∧ q) = q := by simp [h]
theorem and_iff_false' {p q : Prop} (h : ¬ p) : (p ∧ q) = False := by simp [h]
theorem or_iff_true' {p q : Prop} (h : p) : (p ∨ q) = True := by simp [h]
theorem or_iff_right' {p q : Prop} (h : ¬ p) : (p ∨ q) = q := by simp [h]
theorem imp_iff_right' {p q : Prop} (h : p) : (p → q) = q := by simp [h]
theorem imp_iff_true' {p q : Prop} (h : ¬ p) : (p → q) = True := by simp [h]
theorem iff_congr' {p q : Prop} {r : Nat} (h : p = q) (h' : q ↔ r % 2 = 1) : p ↔ r % 2 = 1 := h ▸ h'

theorem bit_iff (r : Nat) : bit r = true ↔ r % 2 = 1 := by simp [bit]
theorem bit_iff_false (r : Nat) : bit r = false ↔ (r ^^^ 1) % 2 = 1 := by
  rw [xor_one, ← bit_iff]; cases bit r <;> simp
theorem bit_eq_iff (r s : Nat) : bit r = bit s ↔ ((r ^^^ s) ^^^ 1) % 2 = 1 := by
  rw [← iff_iff' (bit_iff r).symm.symm (bit_iff s)]; cases bit r <;> cases bit s <;> simp
theorem bit_true {r : Nat} (h : r % 2 = 1) : bit r = true := (bit_iff r).mpr h
theorem bit_false {r : Nat} (h : ¬ r % 2 = 1) : bit r = false := by
  cases e : bit r with | false => rfl | true => exact absurd ((bit_iff r).mp e) h
theorem eq_bit {b : Bool} {r : Nat} (h : b = true ↔ r % 2 = 1) : b = bit r := by
  rw [← bit_iff] at h; cases b <;> cases e : bit r <;> simp_all
theorem decide_bit {p : Prop} [d : Decidable p] {r : Nat} (h : p ↔ r % 2 = 1) : @decide p d = bit r := eq_bit (by simp [h])

theorem not_bit (r : Nat) : (!bit r) = bit (r ^^^ 1) := eq_bit (by rw [xor_one, ← bit_iff]; cases bit r <;> simp)
theorem and_bit (r s : Nat) : (bit r && bit s) = bit (r &&& s) := eq_bit (by rw [and_odd, ← bit_iff, ← bit_iff]; simp)
theorem or_bit (r s : Nat) : (bit r || bit s) = bit (r ||| s) := eq_bit (by rw [or_odd, ← bit_iff, ← bit_iff]; simp)
theorem xor_bit (r s : Nat) : (bit r ^^ bit s) = bit (r ^^^ s) := eq_bit (by
  rw [Nat.xor_mod_two_eq_one, ← bit_iff, ← bit_iff]; cases bit r <;> cases bit s <;> simp)
theorem and_bit_true {r : Nat} (b : Bool) (h : r % 2 = 1) : (bit r && b) = b := by rw [bit_true h]; rfl
theorem and_bit_false {r : Nat} (b : Bool) (h : ¬ r % 2 = 1) : (bit r && b) = false := by rw [bit_false h]; rfl
theorem or_bit_true {r : Nat} (b : Bool) (h : r % 2 = 1) : (bit r || b) = true := by rw [bit_true h]; rfl
theorem or_bit_false {r : Nat} (b : Bool) (h : ¬ r % 2 = 1) : (bit r || b) = b := by rw [bit_false h]; rfl

theorem beq_nat (a b : Nat) : (a == b) = bit (eqN a b) := eq_bit (by rw [← eq_iff]; simp)
theorem natBeq (a b : Nat) : Nat.beq a b = bit (eqN a b) := eq_bit (by rw [← eq_iff]; simp)
theorem natBle (a b : Nat) : Nat.ble a b = bit (leN a b) := eq_bit (by rw [← le_iff]; simp)

/-- case distinctions without control flow -/
theorem sel_of {T : Type} {e : T} {r : Nat} (d : List Nat → T) (xs ys : List Nat) (hl : xs.length = ys.length)
    (hp : r % 2 = 1 → e = d xs) (hn : ¬ r % 2 = 1 → e = d ys) : e = d (List.zipWith (selN r) xs ys) := by
  have key : ∀ (xs ys : List Nat), xs.length = ys.length → List.zipWith (selN r) xs ys = if r % 2 = 1 then xs else ys := by
    intro xs
    induction xs with
    | nil => intro ys h; cases ys with | nil => simp | cons => cases h
    | cons x xs ih =>
      intro ys h
      cases ys with
      | nil => cases h
      | cons y ys => rw [List.zipWith_cons_cons, ih ys (by simpa using h), selN]; split <;> rfl
  rw [key xs ys hl]
  by_cases h : r % 2 = 1
  · rw [ite_eq_left h]; exact hp h
  · rw [ite_eq_right h]; exact hn h

theorem ite_t {p : Prop} [d : Decidable p] {T : Type} {r : Nat} (a b : T) (h : p ↔ r % 2 = 1) (h1 : r % 2 = 1) : @ite T p d a b = a := ite_eq_left (h.mpr h1)
theorem ite_f {p : Prop} [d : Decidable p] {T : Type} {r : Nat} (a b : T) (h : p ↔ r % 2 = 1) (h1 : ¬ r % 2 = 1) : @ite T p d a b = b := ite_eq_right fun x => h1 (h.mp x)
theorem dite_t {p : Prop} [d : Decidable p] {T : Type} {r : Nat} (a : p → T) (b : ¬ p → T) (h : p ↔ r % 2 = 1) (h1 : r % 2 = 1) :
    @dite T p d a b = a (h.mpr h1) := dite_eq_left _
theorem dite_f {p : Prop} [d : Decidable p] {T : Type} {r : Nat} (a : p → T) (b : ¬ p → T) (h : p ↔ r % 2 = 1) (h1 : ¬ r % 2 = 1) :
    @dite T p d a b = b (fun x => h1 (h.mp x)) := dite_eq_right _
theorem cond_t {T : Type} {r : Nat} (a b : T) (h : r % 2 = 1) : cond (bit r) a b = a := by rw [bit_true h]; rfl
theorem cond_f {T : Type} {r : Nat} (a b : T) (h : ¬ r % 2 = 1) : cond (bit r) a b = b := by rw [bit_false h]; rfl

theorem nat_zero {n : Nat} (h : eqN n 0 % 2 = 1) : n = Nat.zero := (eq_iff n 0).mpr h
theorem nat_succ {n : Nat} (h : ¬ eqN n 0 % 2 = 1) : n = Nat.succ (n - 1) := by
  have : n ≠ 0 := fun x => h ((eq_iff n 0).mp x)
  omega

theorem eqRec_const {α : Sort _} {a b : α} {T : Sort _} (m : T) (h : a = b) : Eq.rec (motive := fun _ _ => T) m h = m := by
  cases h; rfl

theorem isTrue_eq {p : Prop} (d : Decidable p) (h : p) : d = isTrue h := Subsingleton.elim _ _
theorem isFalse_eq {p : Prop} (d : Decidable p) (h : ¬ p) : d = isFalse h := Subsingleton.elim _ _
theorem decide_t {p : Prop} {d : Decidable p} {r : Nat} (h : @decide p d = bit r) (h1 : r % 2 = 1) : p := by
  rw [bit_true h1] at h; exact of_decide_eq_true h
theorem decide_f {p : Prop} {d : Decidable p} {r : Nat} (h : @decide p d = bit r) (h1 : ¬ r % 2 = 1) : ¬ p := by
  rw [bit_false h1] at h; exact of_decide_eq_false h

/-! ## Arithmetic on `Nat` -/

theorem min_sel (a b : Nat) : min a b = selN (leN a b) a b := by
  rw [Nat.min_def, selN]; simp only [← le_iff]
theorem max_sel (a b : Nat) : max a b = selN (leN a b) b a := by
  rw [Nat.max_def, selN]; simp only [← le_iff]
theorem shiftLeft_lit (a b : Nat) : a <<< b = a * 2^b := Nat.shiftLeft_eq a b
theorem shiftRight_lit (a b : Nat) : a >>> b = a / 2^b := Nat.shiftRight_eq_div_pow a b
theorem testBit_bit (a i : Nat) : Nat.testBit a i = bit (a / 2^i) := eq_bit (by
  rw [Nat.testBit_eq_decide_div_mod_eq]; simp)

/-- `a^n` by repeated squaring -/
def pow (a n : Nat) : Nat :=
  if _h : n = 0 then 1 else
    if n % 2 = 1 then pow a (n / 2) * pow a (n / 2) * a else pow a (n / 2) * pow a (n / 2)
termination_by n
decreasing_by all_goals omega

theorem pow_eq (a n : Nat) : a ^ n = pow a n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    rw [pow]
    split
    · subst n; rfl
    · rw [← ih (n/2) (by omega), ← Nat.pow_add]
      split
      · rw [← Nat.pow_succ]; congr 1; omega
      · congr 1; omega

def sq (a : Nat) : Nat := a * a
theorem pow_lit_zero (a : Nat) : a ^ 0 = 1 := rfl
theorem pow_lit_one (a : Nat) : a ^ 1 = a := Nat.pow_one a
theorem pow_lit_even (a k : Nat) : a ^ (2*k) = sq (a ^ k) := by rw [sq, ← Nat.pow_add, Nat.two_mul]
theorem pow_lit_odd (a k : Nat) : a ^ (2*k+1) = sq (a ^ k) * a := by rw [Nat.pow_succ, pow_lit_even]

def gcd (a b : Nat) : Nat := if _h : a = 0 then b else gcd (b % a) a
termination_by a
decreasing_by exact Nat.mod_lt _ (by omega)

theorem gcd_eq (a b : Nat) : Nat.gcd a b = gcd a b := by
  induction a, b using gcd.induct with
  | case1 b => rw [gcd]; simp
  | case2 a b h ih => rw [gcd, Nat.gcd_rec, ih]; simp [h]

def log2 (n k : Nat) : Nat := if _h : n < 2 then k else log2 (n / 2) (k + 1)
termination_by n
decreasing_by omega

theorem log2_eq' (n k : Nat) : log2 n k = Nat.log2 n + k := by
  induction n, k using log2.induct with
  | case1 n k h => rw [log2, Nat.log2_def]; simp [h, Nat.not_le.mpr h]
  | case2 n k h ih => rw [log2, dite_eq_right h, ih, Nat.log2_def n, ite_eq_left (by omega)]; omega
theorem log2_eq (n : Nat) : Nat.log2 n = log2 n 0 := (log2_eq' n 0).symm

end Tally

namespace Tally

/-! ## Decisions -/

/-- a decision from its register -/
def decOf {p : Prop} (r : Nat) (h : p ↔ r % 2 = 1) : Decidable p :=
  if h1 : r % 2 = 1 then isTrue (h.mpr h1) else isFalse fun x => h1 (h.mp x)

theorem decOf_eq {p : Prop} (d : Decidable p) (r : Nat) (h : p ↔ r % 2 = 1) : d = decOf r h := Subsingleton.elim _ _
theorem iff_decide {p : Prop} {d : Decidable p} {r : Nat} (h : @decide p d = bit r) : p ↔ r % 2 = 1 := by
  rw [← bit_iff, ← h]; simp
theorem sel_iff {p : Prop} {r x y : Nat} (hp : r % 2 = 1 → (p ↔ x % 2 = 1)) (hn : ¬ r % 2 = 1 → (p ↔ y % 2 = 1)) :
    p ↔ selN r x y % 2 = 1 := by
  rw [selN]; split
  · exact hp ‹_›
  · exact hn ‹_›

theorem odd_of {r : Nat} (h : Nat.beq (r % 2) 1 = true) : r % 2 = 1 := Nat.eq_of_beq_eq_true h
theorem not_odd_of {r : Nat} (h : Nat.beq (r % 2) 1 = false) : ¬ r % 2 = 1 := Nat.ne_of_beq_eq_false h

/-- the part of a heap that a cell may refer to -/
def cut {D : Type} (d0 : D) (hd : Nat → D) (c : Nat) : Nat → D := fun q => if q < c then hd q else d0
theorem cut_eq {D : Type} {d0 : D} {hd : Nat → D} {c q : Nat} (h : leN (q+1) c % 2 = 1) : cut d0 hd c q = hd q :=
  ite_eq_left ((lt_iff q c).mpr h)

end Tally

namespace Tally

/-! ## Integers -/

/-- `m`, or `-m` if `s` is odd -/
def decInt (s m : Nat) : Int := if s % 2 = 1 then -(m : Int) else m
/-- whether `decInt s m` is negative -/
def intNeg (s m : Nat) : Nat := s &&& leN 1 m

theorem intNeg_iff (s m : Nat) : intNeg s m % 2 = 1 ↔ s % 2 = 1 ∧ 1 ≤ m := by rw [intNeg, and_odd, ← le_iff]
theorem decInt_neg (s m : Nat) (h : intNeg s m % 2 = 1) : decInt s m = Int.negSucc (m - 1) := by
  rw [intNeg_iff] at h; rw [decInt, ite_eq_left h.1]; omega
theorem decInt_nonneg (s m : Nat) (h : ¬ intNeg s m % 2 = 1) : decInt s m = Int.ofNat m := by
  rw [intNeg_iff] at h; rw [decInt]; split <;> simp <;> omega

theorem iff_of_decide {p : Prop} (inst : Decidable p) {b : Bool} {r : Nat} (h : @decide p inst = b) (hb : b = bit r) :
    p ↔ r % 2 = 1 := by
  rw [← decide_eq_true_iff (p := p), h, hb, bit_iff]

/-! Bounded quantifiers, as loops -/

/-- `p` holds below `n` -/
def allBelow (p : Nat → Bool) : Nat → Bool
  | 0 => true
  | n+1 => p n && allBelow p n
/-- `p` holds somewhere below `n` -/
def anyBelow (p : Nat → Bool) : Nat → Bool
  | 0 => false
  | n+1 => p n || anyBelow p n

theorem allBelow_iff {p : Nat → Bool} {n : Nat} : allBelow p n = true ↔ ∀ x, x < n → p x = true := by
  induction n with
  | zero => simp [allBelow]
  | succ n ih =>
    rw [allBelow, Bool.and_eq_true, ih]
    refine ⟨fun h x hx => ?_, fun h => ⟨h n (Nat.lt_succ_self n), fun x hx => h x (Nat.lt_succ_of_lt hx)⟩⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h' | h'
    · exact h.2 x h'
    · exact h' ▸ h.1
theorem anyBelow_iff {p : Nat → Bool} {n : Nat} : anyBelow p n = true ↔ ∃ x, x < n ∧ p x = true := by
  induction n with
  | zero => simp [anyBelow]
  | succ n ih =>
    rw [anyBelow, Bool.or_eq_true, ih]
    constructor
    · rintro (h | ⟨x, hx, h⟩)
      · exact ⟨n, Nat.lt_succ_self n, h⟩
      · exact ⟨x, Nat.lt_succ_of_lt hx, h⟩
    · rintro ⟨x, hx, h⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hx with h' | h'
      · exact .inr ⟨x, h', h⟩
      · exact .inl (h' ▸ h)

theorem all_lt (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    (∀ x, x < n → P x) = (allBelow (fun x => decide (P x)) n = true) := by simp [allBelow_iff]
theorem all_le (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    (∀ x, x ≤ n → P x) = (allBelow (fun x => decide (P x)) (n+1) = true) := by simp [allBelow_iff, Nat.lt_succ_iff]
theorem any_lt (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    (∃ x, x < n ∧ P x) = (anyBelow (fun x => decide (P x)) n = true) := by simp [anyBelow_iff]
theorem any_le (n : Nat) (P : Nat → Prop) [DecidablePred P] :
    (∃ x, x ≤ n ∧ P x) = (anyBelow (fun x => decide (P x)) (n+1) = true) := by simp [anyBelow_iff, Nat.lt_succ_iff]
theorem ofNat_val {n : Nat} [NeZero n] (x : Fin n) : Fin.ofNat n x.val = x := Fin.ext (Nat.mod_eq_of_lt x.isLt)
theorem all_fin (n : Nat) [NeZero n] (P : Fin n → Prop) [DecidablePred P] :
    (∀ x, P x) = (allBelow (fun x => decide (P (Fin.ofNat n x))) n = true) := by
  simp only [allBelow_iff, decide_eq_true_eq]
  exact propext ⟨fun h x _ => h _, fun h x => ofNat_val x ▸ h x.val x.isLt⟩
theorem any_fin (n : Nat) [NeZero n] (P : Fin n → Prop) [DecidablePred P] :
    (∃ x, P x) = (anyBelow (fun x => decide (P (Fin.ofNat n x))) n = true) := by
  simp only [anyBelow_iff, decide_eq_true_eq]
  exact propext ⟨fun ⟨x, h⟩ => ⟨x.val, x.isLt, (ofNat_val x).symm ▸ h⟩, fun ⟨x, _, h⟩ => ⟨_, h⟩⟩
theorem all_mem {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (∀ x, x ∈ l → P x) = (l.all (fun x => decide (P x)) = true) := by simp
theorem any_mem {α : Type} (l : List α) (P : α → Prop) [DecidablePred P] :
    (∃ x, x ∈ l ∧ P x) = (l.any (fun x => decide (P x)) = true) := by simp

end Tally
