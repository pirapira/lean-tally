import Tally.Rules

/-!
# Rules for library functions

Every rule is an equation between values in registers, see `Tally.Rules`. Results are kept below the bound
of their type, so that equal values have equal registers.
-/
namespace Tally

/-! ## `Nat` -/

attribute [tally_rule] min_sel max_sel testBit_bit gcd_eq log2_eq

@[tally_rule] theorem shl_rule (a b : Nat) : a <<< b = a * 2^b := Nat.shiftLeft_eq a b
@[tally_rule] theorem shr_rule (a b : Nat) : a >>> b = a / 2^b := Nat.shiftRight_eq_div_pow a b
@[tally_rule] theorem dvd_rule (a b : Nat) : (a ∣ b) = (b % a = 0) := propext (Nat.dvd_iff_mod_eq_zero ..)

/-! ## Machine words -/

section
variable {m : Nat} (x y : Nat)
theorem m_add : (x % m + y % m) % m = (x + y) % m % m := by rw [Nat.mod_mod, ← Nat.add_mod]
theorem m_mul : x % m * (y % m) % m = x * y % m % m := by rw [Nat.mod_mod, ← Nat.mul_mod]
theorem m_self : x % m = x % m % m := (Nat.mod_mod x m).symm
variable (h : 0 < m)
include h
theorem m_div : x % m / y = x % m / y % m := (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) (Nat.mod_lt _ h))).symm
theorem m_mod : x % m % y = x % m % y % m := (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.mod_le ..) (Nat.mod_lt _ h))).symm
theorem m_not : m - 1 - x = (m - 1 - x) % m := (Nat.mod_eq_of_lt (by omega)).symm
end
section
variable (w x y : Nat)
theorem m_and : x % 2^w &&& y = (x % 2^w &&& y) % 2^w :=
  (Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (Nat.two_pow_pos w)))).symm
theorem m_or : x % 2^w ||| y % 2^w = (x % 2^w ||| y % 2^w) % 2^w :=
  (Nat.mod_eq_of_lt (Nat.or_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.mod_lt _ (Nat.two_pow_pos w)))).symm
theorem m_xor : x % 2^w ^^^ y % 2^w = (x % 2^w ^^^ y % 2^w) % 2^w :=
  (Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (Nat.mod_lt _ (Nat.two_pow_pos w)) (Nat.mod_lt _ (Nat.two_pow_pos w)))).symm
end

open Lean in
macro "word_rules" T:ident w:num : command => do
  let f (s : String) := mkIdent (T.getId ++ Name.mkSimple s)
  let nm (s : String) := mkIdent (Name.mkSimple (T.getId.toString ++ "_" ++ s))
  let of := f "ofNat"
  let toNat := f "toNat"
  let inj := f "toNat_inj"
  let t := nm "toNat"
  let pos ← `(Nat.two_pow_pos $w)
  `(section
    variable (x y : Nat)
    @[tally_rule] theorem $t : $toNat ($of x) = x % 2^$w := $(f "toNat_ofNat'")
    @[tally_rule] theorem $(nm "add") : $of x + $of y = $of ((x + y) % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_add"):ident, $t:ident, $t:ident, $t:ident]; exact m_add x y)
    @[tally_rule] theorem $(nm "sub") : $of x - $of y = $of ((2^$w - y % 2^$w + x % 2^$w) % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_sub"):ident, $t:ident, $t:ident, $t:ident]; exact m_self _)
    @[tally_rule] theorem $(nm "mul") : $of x * $of y = $of (x * y % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_mul"):ident, $t:ident, $t:ident, $t:ident]; exact m_mul x y)
    @[tally_rule] theorem $(nm "div") : $of x / $of y = $of (x % 2^$w / (y % 2^$w)) := Iff.mp $inj (by
      rw [$(f "toNat_div"):ident, $t:ident, $t:ident, $t:ident]; exact m_div x _ $pos)
    @[tally_rule] theorem $(nm "mod") : $of x % $of y = $of (x % 2^$w % (y % 2^$w)) := Iff.mp $inj (by
      rw [$(f "toNat_mod"):ident, $t:ident, $t:ident, $t:ident]; exact m_mod x _ $pos)
    @[tally_rule] theorem $(nm "and") : $of x &&& $of y = $of (x % 2^$w &&& y % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_and"):ident, $t:ident, $t:ident, $t:ident]; exact m_and _ x _)
    @[tally_rule] theorem $(nm "or") : $of x ||| $of y = $of (x % 2^$w ||| y % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_or"):ident, $t:ident, $t:ident, $t:ident]; exact m_or _ x y)
    @[tally_rule] theorem $(nm "xor") : $of x ^^^ $of y = $of (x % 2^$w ^^^ y % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_xor"):ident, $t:ident, $t:ident, $t:ident]; exact m_xor _ x y)
    @[tally_rule] theorem $(nm "not") : ~~~ $of x = $of (2^$w - 1 - x % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_not"):ident, $t:ident, $t:ident]; exact m_not _ $pos)
    @[tally_rule] theorem $(nm "neg") : - $of x = $of ((2^$w - x % 2^$w) % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_neg"):ident, $t:ident, $t:ident]; exact m_self _)
    @[tally_rule] theorem $(nm "shl") : $of x <<< $of y = $of (x % 2^$w * 2^(y % 2^$w % $w) % 2^$w) := Iff.mp $inj (by
      rw [$(f "toNat_shiftLeft"):ident, $t:ident, $t:ident, $t:ident, Nat.shiftLeft_eq]; exact m_self _)
    @[tally_rule] theorem $(nm "shr") : $of x >>> $of y = $of (x % 2^$w / 2^(y % 2^$w % $w)) := Iff.mp $inj (by
      rw [$(f "toNat_shiftRight"):ident, $t:ident, $t:ident, $t:ident, Nat.shiftRight_eq_div_pow]; exact m_div x _ $pos)
    @[tally_rule] theorem $(nm "eq") : ($of x = $of y) = (x % 2^$w = y % 2^$w) := propext (by rw [← $inj, $t:ident, $t:ident])
    @[tally_rule] theorem $(nm "lt") : ($of x < $of y) = (x % 2^$w < y % 2^$w) := propext (by
      rw [$(f "lt_iff_toNat_lt"):ident, $t:ident, $t:ident])
    @[tally_rule] theorem $(nm "le") : ($of x ≤ $of y) = (x % 2^$w ≤ y % 2^$w) := propext (by
      rw [$(f "le_iff_toNat_le"):ident, $t:ident, $t:ident])
    end)

open Lean in
macro "word_conv" S:ident v:num T:ident w:num : command => do
  let of (T : TSyntax `ident) := mkIdent (T.getId ++ `ofNat)
  let to := mkIdent (S.getId ++ Name.mkSimple ("to" ++ T.getId.toString))
  let n := mkIdent (Name.mkSimple (S.getId.toString ++ "_to" ++ T.getId.toString))
  `(@[tally_rule] theorem $n (x : Nat) : $to ($(of S) x) = $(of T) (x % 2^$v % 2^$w) :=
      Iff.mp $(mkIdent (T.getId ++ `toNat_inj)) (by simp <;> omega))

word_rules UInt8 8
word_rules UInt16 16
word_rules UInt32 32
word_rules UInt64 64
word_conv UInt8 8 UInt16 16
word_conv UInt8 8 UInt32 32
word_conv UInt8 8 UInt64 64
word_conv UInt16 16 UInt8 8
word_conv UInt16 16 UInt32 32
word_conv UInt16 16 UInt64 64
word_conv UInt32 32 UInt8 8
word_conv UInt32 32 UInt16 16
word_conv UInt32 32 UInt64 64
word_conv UInt64 64 UInt8 8
word_conv UInt64 64 UInt16 16
word_conv UInt64 64 UInt32 32


/-! ## `BitVec` -/

section
variable (w x y i : Nat)
theorem bv_ext {w : Nat} {a : BitVec w} {x : Nat} (h : a.toNat = x % 2^w) : a = BitVec.ofNat w x :=
  BitVec.eq_of_toNat_eq (by rw [h, BitVec.toNat_ofNat])
@[tally_rule] theorem bv_toNat : (BitVec.ofNat w x).toNat = x % 2^w := BitVec.toNat_ofNat ..
@[tally_rule] theorem bv_add : BitVec.ofNat w x + BitVec.ofNat w y = BitVec.ofNat w ((x + y) % 2^w) := bv_ext (by
  rw [BitVec.toNat_add, bv_toNat, bv_toNat]; exact m_add x y)
@[tally_rule] theorem bv_sub : BitVec.ofNat w x - BitVec.ofNat w y = BitVec.ofNat w ((2^w - y % 2^w + x % 2^w) % 2^w) := bv_ext (by
  rw [BitVec.toNat_sub, bv_toNat, bv_toNat]; exact m_self _)
@[tally_rule] theorem bv_mul : BitVec.ofNat w x * BitVec.ofNat w y = BitVec.ofNat w (x * y % 2^w) := bv_ext (by
  rw [BitVec.toNat_mul, bv_toNat, bv_toNat]; exact m_mul x y)
@[tally_rule] theorem bv_div : BitVec.ofNat w x / BitVec.ofNat w y = BitVec.ofNat w (x % 2^w / (y % 2^w)) := bv_ext (by
  rw [BitVec.toNat_udiv, bv_toNat, bv_toNat]; exact m_div x _ (Nat.two_pow_pos w))
@[tally_rule] theorem bv_mod : BitVec.ofNat w x % BitVec.ofNat w y = BitVec.ofNat w (x % 2^w % (y % 2^w)) := bv_ext (by
  rw [BitVec.toNat_umod, bv_toNat, bv_toNat]; exact m_mod x _ (Nat.two_pow_pos w))
@[tally_rule] theorem bv_and : BitVec.ofNat w x &&& BitVec.ofNat w y = BitVec.ofNat w (x % 2^w &&& y % 2^w) := bv_ext (by
  rw [BitVec.toNat_and, bv_toNat, bv_toNat]; exact m_and _ x _)
@[tally_rule] theorem bv_or : BitVec.ofNat w x ||| BitVec.ofNat w y = BitVec.ofNat w (x % 2^w ||| y % 2^w) := bv_ext (by
  rw [BitVec.toNat_or, bv_toNat, bv_toNat]; exact m_or _ x y)
@[tally_rule] theorem bv_xor : BitVec.ofNat w x ^^^ BitVec.ofNat w y = BitVec.ofNat w (x % 2^w ^^^ y % 2^w) := bv_ext (by
  rw [BitVec.toNat_xor, bv_toNat, bv_toNat]; exact m_xor _ x y)
@[tally_rule] theorem bv_not : ~~~ BitVec.ofNat w x = BitVec.ofNat w (2^w - 1 - x % 2^w) := bv_ext (by
  rw [BitVec.toNat_not, bv_toNat]; exact m_not _ (Nat.two_pow_pos w))
@[tally_rule] theorem bv_neg : - BitVec.ofNat w x = BitVec.ofNat w ((2^w - x % 2^w) % 2^w) := bv_ext (by
  rw [BitVec.toNat_neg, bv_toNat]; exact m_self _)
@[tally_rule] theorem bv_shl : BitVec.ofNat w x <<< i = BitVec.ofNat w (x % 2^w * 2^i % 2^w) := bv_ext (by
  rw [BitVec.toNat_shiftLeft, bv_toNat, Nat.shiftLeft_eq]; exact m_self _)
@[tally_rule] theorem bv_shr : BitVec.ofNat w x >>> i = BitVec.ofNat w (x % 2^w / 2^i) := bv_ext (by
  rw [BitVec.toNat_ushiftRight, bv_toNat, Nat.shiftRight_eq_div_pow]; exact m_div x _ (Nat.two_pow_pos w))
@[tally_rule] theorem bv_ushr : BitVec.ushiftRight (BitVec.ofNat w x) i = BitVec.ofNat w (x % 2^w / 2^i) := bv_shr w x i
@[tally_rule] theorem bv_shiftLeft : BitVec.shiftLeft (BitVec.ofNat w x) i = BitVec.ofNat w (x % 2^w * 2^i % 2^w) := bv_shl w x i
@[tally_rule] theorem bv_setWidth (u : Nat) : BitVec.setWidth u (BitVec.ofNat w x) = BitVec.ofNat u (x % 2^w % 2^u) := bv_ext (by
  rw [BitVec.toNat_setWidth, bv_toNat]; exact m_self _)
@[tally_rule] theorem bv_getLsbD : BitVec.getLsbD (BitVec.ofNat w x) i = bit (x % 2^w / 2^i) := by
  rw [BitVec.getLsbD, bv_toNat, testBit_bit]
@[tally_rule] theorem bv_append (u : Nat) : BitVec.ofNat w x ++ BitVec.ofNat u y = BitVec.ofNat (w+u) (x % 2^w * 2^u + y % 2^u) := bv_ext (by
  have hy := Nat.mod_lt y (Nat.two_pow_pos u)
  have hx := Nat.mod_lt x (Nat.two_pow_pos w)
  have e : (x % 2^w) <<< u ||| y % 2^u = x % 2^w * 2^u + y % 2^u := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt hy]
  have hlt : x % 2^w * 2^u + y % 2^u < 2^(w+u) := by
    have := Nat.mul_le_mul_right (2^u) (show x % 2^w + 1 ≤ 2^w from hx)
    rw [Nat.succ_mul] at this
    rw [Nat.pow_add]; omega
  rw [BitVec.toNat_append, bv_toNat, bv_toNat, e, Nat.mod_eq_of_lt hlt])
@[tally_rule] theorem u8_ofBitVec : UInt8.ofBitVec (BitVec.ofNat 8 x) = UInt8.ofNat (x % 2^8) := UInt8.toNat_inj.mp (by
  rw [UInt8.toNat_ofBitVec, bv_toNat, UInt8.toNat_ofNat']; exact m_self _)
@[tally_rule] theorem u8_toBitVec : (UInt8.ofNat x).toBitVec = BitVec.ofNat 8 (x % 2^8) := bv_ext (by
  rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat']; exact m_self _)
@[tally_rule] theorem u16_ofBitVec : UInt16.ofBitVec (BitVec.ofNat 16 x) = UInt16.ofNat (x % 2^16) := UInt16.toNat_inj.mp (by
  rw [UInt16.toNat_ofBitVec, bv_toNat, UInt16.toNat_ofNat']; exact m_self _)
@[tally_rule] theorem u16_toBitVec : (UInt16.ofNat x).toBitVec = BitVec.ofNat 16 (x % 2^16) := bv_ext (by
  rw [UInt16.toNat_toBitVec, UInt16.toNat_ofNat']; exact m_self _)
@[tally_rule] theorem u32_ofBitVec : UInt32.ofBitVec (BitVec.ofNat 32 x) = UInt32.ofNat (x % 2^32) := UInt32.toNat_inj.mp (by
  rw [UInt32.toNat_ofBitVec, bv_toNat, UInt32.toNat_ofNat']; exact m_self _)
@[tally_rule] theorem u32_toBitVec : (UInt32.ofNat x).toBitVec = BitVec.ofNat 32 (x % 2^32) := bv_ext (by
  rw [UInt32.toNat_toBitVec, UInt32.toNat_ofNat']; exact m_self _)
@[tally_rule] theorem u64_ofBitVec : UInt64.ofBitVec (BitVec.ofNat 64 x) = UInt64.ofNat (x % 2^64) := UInt64.toNat_inj.mp (by
  rw [UInt64.toNat_ofBitVec, bv_toNat, UInt64.toNat_ofNat']; exact m_self _)
@[tally_rule] theorem u64_toBitVec : (UInt64.ofNat x).toBitVec = BitVec.ofNat 64 (x % 2^64) := bv_ext (by
  rw [UInt64.toNat_toBitVec, UInt64.toNat_ofNat']; exact m_self _)
@[tally_rule] theorem bv_ofNatLT (h : x < 2^w) : BitVec.ofNatLT x h = BitVec.ofNat w x := bv_ext (by
  rw [BitVec.toNat_ofNatLT, Nat.mod_eq_of_lt h])
@[tally_rule] theorem bv_ofInt (i : Int) : BitVec.ofInt w i = BitVec.ofNat w (i % ((2^w : Nat) : Int)).toNat := bv_ext (by
  rw [BitVec.toNat_ofInt, Nat.mod_eq_of_lt]
  have h : 0 < ((2^w : Nat) : Int) := Int.natCast_pos.mpr (Nat.two_pow_pos w)
  have := Int.emod_lt_of_pos i h; omega)
@[tally_rule] theorem bv_eq : (BitVec.ofNat w x = BitVec.ofNat w y) = (x % 2^w = y % 2^w) := propext (by
  rw [← BitVec.toNat_inj, bv_toNat, bv_toNat])
@[tally_rule] theorem bv_lt : (BitVec.ofNat w x < BitVec.ofNat w y) = (x % 2^w < y % 2^w) := propext (by
  rw [BitVec.lt_def, bv_toNat, bv_toNat])
@[tally_rule] theorem bv_le : (BitVec.ofNat w x ≤ BitVec.ofNat w y) = (x % 2^w ≤ y % 2^w) := propext (by
  rw [BitVec.le_def, bv_toNat, bv_toNat])
end

/-! ## `Fin` -/

section
variable (n x y : Nat) [NeZero n]
theorem fin_ext {n : Nat} [NeZero n] {a : Fin n} {x : Nat} (h : a.val = x % n) : a = Fin.ofNat n x := Fin.ext h
theorem npos : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
@[tally_rule] theorem fin_val : (Fin.ofNat n x).val = x % n := rfl
@[tally_rule] theorem fin_mk (h : x < n) : Fin.mk x h = Fin.ofNat n x := fin_ext (Nat.mod_eq_of_lt h).symm
@[tally_rule] theorem fin_add : Fin.ofNat n x + Fin.ofNat n y = Fin.ofNat n ((x + y) % n) := fin_ext (by rw [Fin.val_add]; exact m_add x y)
@[tally_rule] theorem fin_sub : Fin.ofNat n x - Fin.ofNat n y = Fin.ofNat n ((n - y % n + x % n) % n) := fin_ext (by
  rw [Fin.val_sub]; exact m_self _)
@[tally_rule] theorem fin_mul : Fin.ofNat n x * Fin.ofNat n y = Fin.ofNat n (x * y % n) := fin_ext (by rw [Fin.val_mul]; exact m_mul x y)
@[tally_rule] theorem fin_div : Fin.ofNat n x / Fin.ofNat n y = Fin.ofNat n (x % n / (y % n)) := fin_ext (by
  rw [Fin.div_val]; exact m_div x _ (npos n))
@[tally_rule] theorem fin_mod : Fin.ofNat n x % Fin.ofNat n y = Fin.ofNat n (x % n % (y % n)) := fin_ext (by
  rw [Fin.mod_val]; exact m_mod x _ (npos n))
@[tally_rule] theorem fin_eq : (Fin.ofNat n x = Fin.ofNat n y) = (x % n = y % n) := propext Fin.ext_iff
@[tally_rule] theorem fin_lt : (Fin.ofNat n x < Fin.ofNat n y) = (x % n < y % n) := rfl
@[tally_rule] theorem fin_le : (Fin.ofNat n x ≤ Fin.ofNat n y) = (x % n ≤ y % n) := rfl
end

/-! ## `Char` -/

/-- the code point of `Char.ofNat x` -/
def charVal (x : Nat) : Nat := if x < 0xd800 ∨ (0xdfff < x ∧ x < 0x110000) then x else 0

theorem char_toNat (x : Nat) : (Char.ofNat x).toNat = charVal x := by
  unfold Char.ofNat charVal
  by_cases h : x < 0xd800 ∨ (0xdfff < x ∧ x < 0x110000)
  · rw [ite_eq_left h]; exact congrArg Char.toNat (dite_eq_left h)
  · rw [ite_eq_right h]; exact congrArg Char.toNat (dite_eq_right h)

attribute [tally_rule] char_toNat
@[tally_rule] theorem char_val (x : Nat) : (Char.ofNat x).val = UInt32.ofNat (charVal x) := UInt32.toNat_inj.mp (by
  show (Char.ofNat x).toNat = _
  rw [char_toNat, UInt32_toNat, Nat.mod_eq_of_lt]; unfold charVal; split <;> omega)
@[tally_rule] theorem char_eq (x y : Nat) : (Char.ofNat x = Char.ofNat y) = (charVal x = charVal y) := propext (by
  rw [← Char.toNat_inj, char_toNat, char_toNat])

/-! ## `Int`: a sign, which is odd for negative numbers, and the absolute value -/

section
variable (s m t n : Nat)

theorem decInt_even {s : Nat} (h : ¬ s % 2 = 1) (m : Nat) : decInt s m = m := ite_eq_right h
theorem decInt_odd {s : Nat} (h : s % 2 = 1) (m : Nat) : decInt s m = -(m : Int) := ite_eq_left h

@[tally_rule] theorem int_ofNat : Int.ofNat n = decInt 0 n := rfl
@[tally_rule] theorem int_negSucc : Int.negSucc n = decInt 1 (n+1) := rfl
@[tally_rule] theorem int_neg : - decInt s m = decInt (s ^^^ 1) m := by
  have h := xor_one s
  by_cases hs : s % 2 = 1
  · rw [decInt_odd hs, decInt_even (by rw [h]; simpa using hs)]; omega
  · rw [decInt_even hs, decInt_odd (h.mpr hs)]

/-- the sign of a sum -/
def addS : Nat := selN (eqN (s % 2) (t % 2)) s (selN (leN n m) s t)
def addM : Nat := selN (eqN (s % 2) (t % 2)) (m + n) (m - n + (n - m))
@[tally_rule] theorem int_add : decInt s m + decInt t n = decInt (addS s m t n) (addM s m t n) := by
  unfold decInt addS addM selN eqN leN
  repeat' split
  all_goals omega
@[tally_rule] theorem int_sub : decInt s m - decInt t n = decInt (addS s m (t ^^^ 1) n) (addM s m (t ^^^ 1) n) := by
  rw [Int.sub_eq_add_neg, int_neg, int_add]
@[tally_rule] theorem int_mul : decInt s m * decInt t n = decInt (s ^^^ t) (m * n) := by
  have h := @Nat.xor_mod_two_eq_one s t
  unfold decInt
  by_cases hs : s % 2 = 1 <;> by_cases ht : t % 2 = 1 <;> simp [h, hs, ht, Int.neg_mul, Int.mul_neg]

theorem ediv_nat (m n : Nat) : (-(m : Int)) / (n : Int) = -(((m + (n - 1)) / n : Nat) : Int) := by
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; simp
  · rcases Nat.eq_zero_or_pos m with h' | h'
    · subst h'; rw [Nat.div_eq_of_lt (by omega)]; simp
    · have e : -(m : Int) = Int.negSucc (m - 1) := by omega
      rw [e, Int.negSucc_ediv _ (by omega)]
      have : m + (n - 1) = (m - 1) + n := by omega
      rw [this, Nat.add_div_right _ h]
      simp; rfl
@[tally_rule] theorem int_div : decInt s m / decInt t n = decInt (s ^^^ t) ((m + selN s (n - 1) 0) / n) := by
  have h := @Nat.xor_mod_two_eq_one s t
  unfold decInt selN
  by_cases hs : s % 2 = 1 <;> by_cases ht : t % 2 = 1 <;> simp only [h, hs, ht, ite_true, ite_false, Int.ediv_neg, ediv_nat] <;> simp

/-- the absolute value of a remainder -/
def modM (r : Nat) : Nat := selN s (selN (eqN n 0) r (selN (eqN r 0) 0 (n - r))) r
@[tally_rule] theorem int_mod : decInt s m % decInt t n = decInt (s &&& eqN n 0) (modM s n (m % n)) := by
  have ht : decInt s m % decInt t n = decInt s m % (n : Int) := by
    by_cases ht : t % 2 = 1
    · rw [decInt_odd ht, Int.emod_neg]
    · rw [decInt_even ht]
  have h := and_odd s (eqN n 0)
  rw [ht]
  by_cases hs : s % 2 = 1
  · rcases Nat.eq_zero_or_pos n with h0 | h0
    · subst h0
      rw [decInt_odd hs, decInt_odd (h.mpr ⟨hs, by simp [eqN]⟩)]
      simp [modM, selN, eqN, hs]
    · have hn : n ≠ 0 := by omega
      rw [decInt_odd hs, decInt_even (fun x => by simp [eqN, hn] at x)]
      have hd := Nat.div_add_mod m n
      have hr := Nat.mod_lt m h0
      simp only [modM, selN, eqN, hs, hn, ite_true, ite_false]
      by_cases hz : m % n = 0
      · simp only [hz, ite_true]
        rw [Int.emod_eq_zero_of_dvd]; · simp
        exact Int.dvd_neg.mpr (by exact_mod_cast Nat.dvd_of_mod_eq_zero hz)
      · simp only [hz, ite_false]
        have : -(m : Int) = ((n - m % n : Nat) : Int) + (n : Int) * (-((m / n : Nat) : Int) - 1) := by
          have hd' : (n : Int) * ((m / n : Nat) : Int) + ((m % n : Nat) : Int) = m := by exact_mod_cast hd
          rw [Int.mul_sub, Int.mul_neg, Int.ofNat_sub (by omega)]; omega
        rw [this, Int.add_mul_emod_self_left]
        rw [Int.emod_eq_of_lt] <;> simp <;> omega
  · rw [decInt_even hs, decInt_even (fun x => hs (h.mp x).1)]
    simp [modM, selN, hs]

@[tally_rule] theorem int_toNat : (decInt s m).toNat = selN s 0 m := by unfold decInt selN; split <;> simp
@[tally_rule] theorem int_natAbs : (decInt s m).natAbs = m := by unfold decInt; split <;> simp
@[tally_rule] theorem int_eq : (decInt s m = decInt t n) = (m = n ∧ (s % 2 = t % 2 ∨ m = 0)) := propext (by
  unfold decInt; split <;> split <;> constructor <;> omega)
def ltI : Nat := selN (intNeg s m) (selN (intNeg t n) (leN (n+1) m) 1) (selN (intNeg t n) 0 (leN (m+1) n))
theorem decInt_cases : (intNeg s m % 2 = 1 ∧ decInt s m = -(m : Int) ∧ 1 ≤ m) ∨ (¬ intNeg s m % 2 = 1 ∧ decInt s m = m) := by
  by_cases h : intNeg s m % 2 = 1
  · have h' := (intNeg_iff s m).mp h
    exact .inl ⟨h, decInt_odd h'.1 m, h'.2⟩
  · exact .inr ⟨h, decInt_nonneg s m h⟩
@[tally_rule] theorem int_lt : (decInt s m < decInt t n) = (ltI s m t n % 2 = 1) := propext (by
  unfold ltI selN
  rcases decInt_cases s m with ⟨a, e, h⟩ | ⟨a, e⟩ <;> rcases decInt_cases t n with ⟨b, e', h'⟩ | ⟨b, e'⟩ <;>
    rw [e, e'] <;> simp only [a, b, ite_true, ite_false]
  · rw [← lt_iff]; omega
  · exact ⟨fun _ => by simp, fun _ => by omega⟩
  · exact ⟨fun _ => by omega, fun h => by simp at h⟩
  · rw [← lt_iff]; omega)
@[tally_rule] theorem int_le : (decInt s m ≤ decInt t n) = ¬ (ltI t n s m % 2 = 1) := by
  rw [← int_lt]; exact propext Int.not_lt.symm
end

end Tally
