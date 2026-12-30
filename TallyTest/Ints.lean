import TallyTest.Traced

/-! `Int` arguments (issue 8). -/

def down (n : Nat) (a : Int) : Int := if n = 0 then a else down (n - 1) (a - n)
traced theorem down_ok : down 3000 5 = -4501495 := by tally
def zigzag (n : Nat) (x : Int) : Int := if n = 0 then x else zigzag (n - 1) (if x > 10 then x - 25 else x * 2 + 3)
traced theorem zigzag_ok : zigzag 20 (-3) = -3 := by tally
def mixed (n : Nat) (x acc : Int) : Int := if n = 0 then acc else mixed (n - 1) (x + 1) (acc * 3 % 1001 + x / 7 * (x % 5) - x / (-3) + x % (-4) - (-x))
traced theorem mixed_ok : mixed 100 (-50) 0 = 123 := by tally

-- every sign, around zero, for the operations that Lean defines by cases
def ops (x y : Int) : List Int :=
  [x + y, x - y, x * y, x / y, x % y, -x, x.tdiv y, x.tmod y, x.fdiv y, x.fmod y, max x y, min x y, x.natAbs, x.toNat, x.sign]
def tests (x y : Int) : List Bool := [x < y, x ≤ y, x = y, x ≠ y, x > y, x ≥ y, x ∣ y]
def small : List Int := [-3, -2, -1, 0, 1, 2, 3]
def table : List (List Int) := small.flatMap fun x => small.map fun y => ops x y
def decisions : List (List Bool) := small.flatMap fun x => small.map fun y => tests x y
theorem ops_ok : table = [
    [-6, 0, 9, 1, 0, 3, 1, 0, 1, 0, -3, -3, 3, 0, -1],
    [-5, -1, 6, 2, 1, 3, 1, -1, 1, -1, -2, -3, 3, 0, -1],
    [-4, -2, 3, 3, 0, 3, 3, 0, 3, 0, -1, -3, 3, 0, -1],
    [-3, -3, 0, 0, -3, 3, 0, -3, 0, -3, 0, -3, 3, 0, -1],
    [-2, -4, -3, -3, 0, 3, -3, 0, -3, 0, 1, -3, 3, 0, -1],
    [-1, -5, -6, -2, 1, 3, -1, -1, -2, 1, 2, -3, 3, 0, -1],
    [0, -6, -9, -1, 0, 3, -1, 0, -1, 0, 3, -3, 3, 0, -1],
    [-5, 1, 6, 1, 1, 2, 0, -2, 0, -2, -2, -3, 2, 0, -1],
    [-4, 0, 4, 1, 0, 2, 1, 0, 1, 0, -2, -2, 2, 0, -1],
    [-3, -1, 2, 2, 0, 2, 2, 0, 2, 0, -1, -2, 2, 0, -1],
    [-2, -2, 0, 0, -2, 2, 0, -2, 0, -2, 0, -2, 2, 0, -1],
    [-1, -3, -2, -2, 0, 2, -2, 0, -2, 0, 1, -2, 2, 0, -1],
    [0, -4, -4, -1, 0, 2, -1, 0, -1, 0, 2, -2, 2, 0, -1],
    [1, -5, -6, -1, 1, 2, 0, -2, -1, 1, 3, -2, 2, 0, -1],
    [-4, 2, 3, 1, 2, 1, 0, -1, 0, -1, -1, -3, 1, 0, -1],
    [-3, 1, 2, 1, 1, 1, 0, -1, 0, -1, -1, -2, 1, 0, -1],
    [-2, 0, 1, 1, 0, 1, 1, 0, 1, 0, -1, -1, 1, 0, -1],
    [-1, -1, 0, 0, -1, 1, 0, -1, 0, -1, 0, -1, 1, 0, -1],
    [0, -2, -1, -1, 0, 1, -1, 0, -1, 0, 1, -1, 1, 0, -1],
    [1, -3, -2, -1, 1, 1, 0, -1, -1, 1, 2, -1, 1, 0, -1],
    [2, -4, -3, -1, 2, 1, 0, -1, -1, 2, 3, -1, 1, 0, -1],
    [-3, 3, 0, 0, 0, 0, 0, 0, 0, 0, 0, -3, 0, 0, 0],
    [-2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0],
    [-1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, -1, 0, 0, 0],
    [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
    [1, -1, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
    [2, -2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0],
    [3, -3, 0, 0, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
    [-2, 4, -3, 0, 1, -1, 0, 1, -1, -2, 1, -3, 1, 1, 1],
    [-1, 3, -2, 0, 1, -1, 0, 1, -1, -1, 1, -2, 1, 1, 1],
    [0, 2, -1, -1, 0, -1, -1, 0, -1, 0, 1, -1, 1, 1, 1],
    [1, 1, 0, 0, 1, -1, 0, 1, 0, 1, 1, 0, 1, 1, 1],
    [2, 0, 1, 1, 0, -1, 1, 0, 1, 0, 1, 1, 1, 1, 1],
    [3, -1, 2, 0, 1, -1, 0, 1, 0, 1, 2, 1, 1, 1, 1],
    [4, -2, 3, 0, 1, -1, 0, 1, 0, 1, 3, 1, 1, 1, 1],
    [-1, 5, -6, 0, 2, -2, 0, 2, -1, -1, 2, -3, 2, 2, 1],
    [0, 4, -4, -1, 0, -2, -1, 0, -1, 0, 2, -2, 2, 2, 1],
    [1, 3, -2, -2, 0, -2, -2, 0, -2, 0, 2, -1, 2, 2, 1],
    [2, 2, 0, 0, 2, -2, 0, 2, 0, 2, 2, 0, 2, 2, 1],
    [3, 1, 2, 2, 0, -2, 2, 0, 2, 0, 2, 1, 2, 2, 1],
    [4, 0, 4, 1, 0, -2, 1, 0, 1, 0, 2, 2, 2, 2, 1],
    [5, -1, 6, 0, 2, -2, 0, 2, 0, 2, 3, 2, 2, 2, 1],
    [0, 6, -9, -1, 0, -3, -1, 0, -1, 0, 3, -3, 3, 3, 1],
    [1, 5, -6, -1, 1, -3, -1, 1, -2, -1, 3, -2, 3, 3, 1],
    [2, 4, -3, -3, 0, -3, -3, 0, -3, 0, 3, -1, 3, 3, 1],
    [3, 3, 0, 0, 3, -3, 0, 3, 0, 3, 3, 0, 3, 3, 1],
    [4, 2, 3, 3, 0, -3, 3, 0, 3, 0, 3, 1, 3, 3, 1],
    [5, 1, 6, 1, 1, -3, 1, 1, 1, 1, 3, 2, 3, 3, 1],
    [6, 0, 9, 1, 0, -3, 1, 0, 1, 0, 3, 3, 3, 3, 1]] := by tally
theorem tests_ok : decisions = [
    [false, true, true, false, false, true, true],
    [true, true, false, true, false, false, false],
    [true, true, false, true, false, false, false],
    [true, true, false, true, false, false, true],
    [true, true, false, true, false, false, false],
    [true, true, false, true, false, false, false],
    [true, true, false, true, false, false, true],
    [false, false, false, true, true, true, false],
    [false, true, true, false, false, true, true],
    [true, true, false, true, false, false, false],
    [true, true, false, true, false, false, true],
    [true, true, false, true, false, false, false],
    [true, true, false, true, false, false, true],
    [true, true, false, true, false, false, false],
    [false, false, false, true, true, true, true],
    [false, false, false, true, true, true, true],
    [false, true, true, false, false, true, true],
    [true, true, false, true, false, false, true],
    [true, true, false, true, false, false, true],
    [true, true, false, true, false, false, true],
    [true, true, false, true, false, false, true],
    [false, false, false, true, true, true, false],
    [false, false, false, true, true, true, false],
    [false, false, false, true, true, true, false],
    [false, true, true, false, false, true, true],
    [true, true, false, true, false, false, false],
    [true, true, false, true, false, false, false],
    [true, true, false, true, false, false, false],
    [false, false, false, true, true, true, true],
    [false, false, false, true, true, true, true],
    [false, false, false, true, true, true, true],
    [false, false, false, true, true, true, true],
    [false, true, true, false, false, true, true],
    [true, true, false, true, false, false, true],
    [true, true, false, true, false, false, true],
    [false, false, false, true, true, true, false],
    [false, false, false, true, true, true, true],
    [false, false, false, true, true, true, false],
    [false, false, false, true, true, true, true],
    [false, false, false, true, true, true, false],
    [false, true, true, false, false, true, true],
    [true, true, false, true, false, false, false],
    [false, false, false, true, true, true, true],
    [false, false, false, true, true, true, false],
    [false, false, false, true, true, true, false],
    [false, false, false, true, true, true, true],
    [false, false, false, true, true, true, false],
    [false, false, false, true, true, true, false],
    [false, true, true, false, false, true, true]] := by tally

-- zero has one value but two encodings: they are equal wherever they appear
def zeros (n : Nat) (x : Int) : List Int := if n = 0 then [] else (x - x) :: (x + -x) :: (-(x - x)) :: zeros (n - 1) (-x)
traced theorem zeros_ok : zeros 3 5 = [0, 0, 0, 0, 0, 0, 0, 0, 0] := by tally
traced theorem zeros_same : zeros 2 5 = zeros 2 7 ∧ (zeros 3 5).all (· == 0) ∧ (zeros 3 5).contains (-0) := by tally
false_goal example : zeros 2 5 = [0, 0, 0, 0, 0, 1] := by tally
theorem zero_pair : ((-3 : Int) + 3, 1) = (0, 1) := by tally
structure P where
  x : Int
  y : Option Int
deriving DecidableEq
def P.neg (p : P) : P := ⟨-p.x, p.y.map (- ·)⟩
def fixed (n : Nat) (p : P) (a : Nat) : Nat := if n = 0 then a else fixed (n - 1) p.neg (if p.neg = p then a + 1 else a)
theorem zero_struct : (P.mk 0 (some 0)).neg = ⟨0, some 0⟩ ∧ fixed 5 ⟨0, some 0⟩ 0 = 5 ∧ fixed 5 ⟨0, some 1⟩ 0 = 0 := by tally
