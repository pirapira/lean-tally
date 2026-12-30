import TallyTest.Traced

/-! Computing a value that is not known before (issue 4). -/

def sum (b a : Nat) : Nat := if b = 0 then a else sum (b - 1) (a + b)
def tri (n : Nat) : Nat := sum n 0
def fact (n : Nat) : Nat := if n = 0 then 1 else n * fact (n - 1)
def countdown (n : Nat) (l : List Nat) : List Nat := if n = 0 then l else countdown (n - 1) (n :: l)

/-- info: fact 25 = 15511210043330985984000000 -/
#guard_msgs in #tally fact 25
/-- info: countdown 5 [] = [1, 2, 3, 4, 5] -/
#guard_msgs in #tally countdown 5 []
/-- info: List.map (fun x => (x, x % 2 == 0, ↑x - 2)) (countdown 3 []) = [(1, false, -1), (2, true, 0), (3, false, 1)] -/
#guard_msgs in #tally (countdown 3 []).map fun (x : Nat) => (x, x % 2 == 0, (x : Int) - 2)
/-- info: 3 - 5 = 254 -/
#guard_msgs in #tally (3 : UInt8) - 5
/-- info: 12 * 7 = 20#5 -/
#guard_msgs in #tally (12 : BitVec 5) * 7
/-- info: 7 + 7 = 5 -/
#guard_msgs in #tally (7 : Fin 9) + 7
/-- info: (some 'a', "ab" ++ "c", #[1].push 2) = (some 'a', "abc", #[1, 2]) -/
#guard_msgs in #tally (some 'a', "ab" ++ "c", #[1].push 2)
/-- info: decide (sum 5 0 < 3) = false -/
#guard_msgs in #tally sum 5 0 < 3
/-- info: BitVec.extractLsb' 2 4 165#8 = 9#4 -/
#guard_msgs in #tally BitVec.extractLsb' 2 4 0xa5#8
/-- info: [3, 4].length = 2 -/
#guard_msgs in #tally [3, 4].length

-- with code equations
def slow (n : Nat) : Nat := if n = 0 then 0 else slow (n - 1) + 1
theorem slow_eq (n : Nat) : slow n = n := by
  induction n with
  | zero => simp [slow]
  | succ n ih => rw [slow]; simp [ih]
/-- info: slow 1000000000000 = 1000000000000 -/
#guard_msgs in #tally slow 1000000000000 using [slow_eq]
theorem slow_big : slow 1000000000000 < slow 1000000000001 := by
  rw [tally% (slow 1000000000000) using [slow_eq]]; tally [slow_eq]

-- in a proof
theorem rewrite (x : Nat) (h : x = 55) : tri 10 + x = 110 := by rw [tally% (tri 10), h]
theorem in_conv (x : Nat) (h : x = 55) : x = tri 10 := by
  conv => rhs; tally
  exact h
theorem as_term : tri 10 = 55 := tally% (tri 10)
#guard_msgs (drop error) in example (n : Nat) : tri n = 55 := by rw [tally% (tri n)]

-- a name for a value
tally_def big := fact 30
/-- info: big.eq : fact 30 = big -/
#guard_msgs in #check big.eq
theorem use_big : fact 30 % 1000007 = 790627 := by rw [big.eq]; tally
/-- info: 'big.eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms big.eq
tally_def primes : List Nat := (List.range 30).filter fun n => n ≥ 2 && (List.range n).all fun d => d < 2 || n % d != 0
/-- info: primes = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29] -/
#guard_msgs in #tally primes
