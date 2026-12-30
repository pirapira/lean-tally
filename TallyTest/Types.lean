import TallyTest.Traced

/-! Arguments and results of other types (issue 7). -/

def pairs (n : Nat) (p : Nat × Nat) : Nat × Nat := match n with
  | 0 => p
  | n+1 => pairs n (p.2, p.1 + p.2)
traced theorem pairs_ok : pairs 90 (0, 1) = (2880067194370816120, 4660046610375530309) := by tally
def fin (n : Nat) (x : Fin 101) : Fin 101 := if n = 0 then x else fin (n - 1) (x * 3 + 1 - x / 7)
traced theorem fin_ok : fin 3000 2 = 59 := by tally
def bv (n : Nat) (x : BitVec 32) : BitVec 32 := if n = 0 then x else bv (n - 1) (x * 5 + 7 ^^^ (x >>> 3) ||| ~~~ x)
traced theorem bv_ok : bv 3000 2 = 0x7db6ffff#32 := by tally
def bv12 (n : Nat) (x : BitVec 12) : BitVec 12 := if x < 5 then x + BitVec.ofNat 12 n else if n = 0 then x else bv12 (n - 1) (x * 5 + 7)
traced theorem bv12_ok : bv12 100 77 = 0x821#12 := by tally
def u8 (n : Nat) (x : UInt8) : UInt8 := if n = 0 then x else u8 (n - 1) (x * 7 + 3 - x / 2)
traced theorem u8_ok : u8 1000 1 = 114 := by tally
def u16 (n : Nat) (x : UInt16) : UInt16 := if n = 0 then x else u16 (n - 1) (x * 7 + x.toNat.toUInt16 % 11)
traced theorem u16_ok : u16 1000 1 = 32626 := by tally
def u32 (n : Nat) (x : UInt32) : UInt32 := if n = 0 then x else
  let x := x ^^^ (x <<< 13); let x := x ^^^ (x >>> 17); u32 (n - 1) (x ^^^ (x <<< 5))
traced theorem u32_ok : u32 3000 1 = 3986913824 := by tally
def bools (n : Nat) (b c : Bool) : Bool := if n = 0 then b else bools (n - 1) (b ^^ c) (!b || n % 7 == 3)
traced theorem bool_ok : bools 1000 true false = false := by tally
def chars (n : Nat) (c : Char) : Char := if n = 0 then c else chars (n - 1) (if c = 'z' then 'a' else Char.ofNat (c.toNat + 1))
traced theorem chars_ok : chars 100 'q' = 'm' := by tally
def opt (n : Nat) (o : Option Nat) : Option Nat := match n, o with
  | 0, o => o
  | n+1, none => opt n (some n)
  | n+1, some x => opt n (if x % 3 = 0 then none else some (x + 1))
traced theorem opt_ok : opt 100 none = some 2 := by tally

-- literals beyond the size of the type
theorem reduced : [UInt8.ofNat (250 + 10), 260] = [4, 4] ∧ [(17 : Fin 5)] = [2] ∧ [Fin.ofNat 5 (10 + 7)] = [2] ∧
    [BitVec.ofNat 5 (30 + 7)] = [5#5] ∧ [BitVec.ofInt 5 (-1)] = [31#5] ∧ [Char.ofNat 0xd800, 'a'] = [Char.ofNat 0, 'a'] ∧
    ((300 : UInt16).toUInt8, 1) = (44, 1) := by tally
theorem reduced' : [UInt8.ofNat (250 + 10)] = [4] := by tally
false_goal example : [UInt8.ofNat (250 + 10)] = [5] := by tally

-- conversions, and `BitVec` as signed numbers
theorem signed : (-5 : BitVec 8).toInt = -5 ∧ BitVec.slt (-5 : BitVec 8) 3 ∧ BitVec.sdiv (-5 : BitVec 8) 3 = 255#8 ∧
    BitVec.sshiftRight (-5 : BitVec 8) 1 = 253#8 ∧ (0xa5#8).signExtend 12 = 0xfa5#12 ∧ 0xa5#8 ++ 3#4 = 0xa53#12 ∧
    BitVec.extractLsb' 2 4 0xa5#8 = 9#4 ∧ (0xa5#8).rotateLeft 3 = 45#8 ∧ (0xa5#8).getLsbD 2 ∧ (0xa5#8).msb := by tally

-- an enumeration and a structure: nothing has to be declared about them
inductive Color | red | green | blue
deriving DecidableEq
def Color.next : Color → Color
  | red => green
  | green => blue
  | blue => red
def turn (n : Nat) (c : Color) : Color := if n = 0 then c else turn (n - 1) c.next
traced theorem turn_ok : turn 3001 .red = .green := by tally
structure Point where
  x : Nat
  y : Nat × Color
deriving DecidableEq
def Point.step (p : Point) : Point := { p with x := p.y.1, y.1 := (p.x + p.y.1) % 1000 }
def walk (n : Nat) (p : Point) : Point := if n = 0 then p else walk (n - 1) p.step
traced theorem walk_ok : walk 3000 ⟨0, 1, .red⟩ = ⟨0, 1, .red⟩ := by tally
-- a type with parameters and different fields in its constructors
inductive Shape (α : Type)
  | dot
  | box (a : α) (b : Bool)
  | named (c : Char) (a : α)
deriving DecidableEq
def Shape.step : Shape Nat → Shape Nat
  | dot => box 3 true
  | box a true => box (a + 1) (a % 5 != 0)
  | box a false => named 'x' a
  | named c a => if a > 100 then dot else box (2 * a) (c == 'x')
def shapes (n : Nat) (s : Shape Nat) : Shape Nat := if n = 0 then s else shapes (n - 1) s.step
traced theorem shapes_ok : shapes 1000 .dot = .box 16 false := by tally

/-! A type with a proof inside needs a view: a function from a type that `tally` knows, and rules for the operations. -/
structure Mod7 where
  val : Nat
  lt : val < 7
deriving DecidableEq
@[tally_view] def Mod7.of (n : Nat) : Mod7 := ⟨n % 7, Nat.mod_lt _ (by decide)⟩
instance : Mul Mod7 := ⟨fun a b => .of (a.val * b.val)⟩
@[tally_rule] theorem Mod7.of_mul (a b : Nat) : Mod7.of a * Mod7.of b = Mod7.of (a * b % 7) := by
  simp only [HMul.hMul, Mul.mul, Mod7.of]
  exact (Mod7.mk.injEq ..).mpr (by simp only [Nat.mul_eq]; rw [Nat.mod_mod, ← Nat.mul_mod])
@[tally_rule] theorem Mod7.of_eq (a b : Nat) : (Mod7.of a = Mod7.of b) = (a % 7 = b % 7) := by simp [Mod7.of]
def power (n : Nat) (a b : Mod7) : Mod7 := if n = 0 then b else power (n - 1) a (b * a)
traced theorem view_ok : power 1000 (.of 3) (.of 1) = .of 4 := by tally
false_goal example : power 1000 (.of 3) (.of 1) = .of 5 := by tally
-- a pair of them
traced theorem view_pair : (power 1000 (.of 3) (.of 1), 1) = (.of 11, 1) := by tally
