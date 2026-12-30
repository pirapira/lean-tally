import TallyTest.Traced

/-! Recursion that is not a loop, trees and arrays (issue 13). `Maps.lean` is about `Std.TreeMap`. -/

def triN (n : Nat) : Nat := if n = 0 then 0 else n + triN (n - 1)
/-- trace: [tally] checked by trace: 30001 table rows -/
#guard_msgs in set_option trace.tally true in theorem deep : triN 30000 = 450015000 := by tally
def fibN : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => fibN n + fibN (n + 1)
-- equal calls are computed once
/-- trace: [tally] checked by trace: 91 table rows -/
#guard_msgs in set_option trace.tally true in theorem shared : fibN 90 = 2880067194370816120 := by tally
def ack (m n : Nat) : Nat := if m = 0 then n + 1 else if n = 0 then ack (m - 1) 1 else ack (m - 1) (ack m (n - 1))
termination_by (m, n)
decreasing_by all_goals first | exact Prod.Lex.left _ _ (by omega) | exact Prod.Lex.right _ (by omega)
traced theorem ack_ok : ack 2 9 = 21 := by tally

inductive Tree
  | leaf
  | node (l : Tree) (x : Nat) (r : Tree)
deriving DecidableEq
def Tree.insert (y : Nat) : Tree → Tree
  | leaf => node leaf y leaf
  | node l x r => if y < x then node (l.insert y) x r else if x < y then node l x (r.insert y) else node l x r
def Tree.size : Tree → Nat
  | leaf => 0
  | node l _ r => l.size + r.size + 1
def Tree.list : Tree → List Nat → List Nat
  | leaf, a => a
  | node l x r, a => l.list (x :: r.list a)
def build (n k : Nat) (t : Tree) : Tree := if n = 0 then t else build (n - 1) ((k * 7919 + 13) % 10007) (t.insert k)
traced theorem build_ok : (build 300 1 .leaf).size = 300 := by tally
traced theorem list_ok : (build 5 1 .leaf).list [] = [1, 2188, 4668, 7932, 9589] := by tally
traced theorem tree_eq : build 2 1 .leaf = .node .leaf 1 (.node .leaf 7932 .leaf) := by tally
false_goal example : build 2 1 .leaf = .node .leaf 1 (.node .leaf 7933 .leaf) := by tally
-- several types that refer to each other
mutual
inductive Rose
  | mk (x : Nat) (l : Roses)
inductive Roses
  | nil
  | cons (r : Rose) (l : Roses)
end
def Rose.grow (n : Nat) : Rose := if n = 0 then .mk 1 .nil else .mk n (.cons (grow (n - 1)) (.cons (grow (n / 2)) .nil))
termination_by n
decreasing_by all_goals omega
mutual
def Rose.sum : Rose → Nat
  | .mk x l => x + l.sum
def Roses.sum : Roses → Nat
  | .nil => 0
  | .cons r l => r.sum + l.sum
end
traced theorem rose_ok : (Rose.grow 20).sum = 1394 := by tally
-- a type inside a list
inductive Term
  | num (n : Nat)
  | add (l : List Term)
def Term.eval : Term → Nat
  | num n => n
  | add l => (l.map eval).sum
traced theorem term_ok : (Term.add [.num 3, .add [.num 4, .num 5], .add []]).eval = 12 := by tally

/-! Arrays -/
def readWrite (n : Nat) (a : Array Nat) (s : Nat) : Nat := if n = 0 then s else readWrite (n - 1) (a.set! (n % 100) n) (s + a[n * 7 % 100]!)
traced theorem readWrite_ok : readWrite 1000 (Array.replicate 100 0) 0 = 498613 := by tally
def squares (n : Nat) (a : Array Nat) : Array Nat := if n = 0 then a else squares (n - 1) (a.push (n * n))
traced theorem squares_ok : squares 5 #[] = #[25, 16, 9, 4, 1] := by tally
false_goal example : squares 5 #[] = #[25, 16, 9, 4, 2] := by tally
false_goal example : squares 5 #[] = #[25, 16, 9, 4] := by tally
def sieve (n i j : Nat) (a : Array Bool) : Array Bool :=
  if i * i > n then a else if j > n then sieve n (i + 1) ((i + 1) * (i + 1)) a else sieve n i (j + i) (a.set! j false)
partial_fixpoint
traced theorem sieve_ok : (sieve 1000 2 4 (Array.replicate 1001 true)).toList.countP id = 170 := by tally
def sumA (a : Array Nat) (i s : Nat) : Nat := if h : i < a.size then sumA a (i + 1) (s + a[i]) else s
traced theorem sumA_ok : sumA #[1, 2, 3, 4, 5, 6, 7, 8, 9, 10] 0 0 = 55 := by tally
traced theorem ops_ok : (#[1, 2, 3].map (· + 1)).foldl (· + ·) 0 = 9 ∧ #[1, 2, 3].contains 3 ∧ ¬ #[1, 2, 3].any (· > 3) ∧
    #[1, 2, 3].size = 3 ∧ #[7, 8][1]! = 8 ∧ #[7, 8][2]? = none := by tally
traced theorem changes_ok : #[1, 2, 3].swapIfInBounds 0 2 = #[3, 2, 1] ∧ #[1, 2].pop = #[1] ∧ #[1, 2] ++ #[3] = #[1, 2, 3] ∧
    #[1, 2, 3].reverse = #[3, 2, 1] ∧ #[1, 2, 3].filter (· != 2) = #[1, 3] := by tally
def bubble (n : Nat) (a : Array Nat) : Array Nat := Id.run do
  let mut a := a
  for i in [0:n] do
    for j in [0:n - 1 - i] do
      if a[j]! > a[j+1]! then a := a.swapIfInBounds j (j + 1)
  return a
traced theorem bubble_ok : bubble 6 #[5, 3, 8, 1, 9, 2] = #[1, 2, 3, 5, 8, 9] := by tally
-- arrays that were built in different ways are equal, also inside other values
def pops (n : Nat) (a : Array Nat) : Array Nat := if n = 0 then a else pops (n - 1) a.pop
traced theorem inside_some : some (pops 3 (squares 5 #[])) = some #[25, 16] := by tally
traced theorem inside_pair : (pops 2 #[1, 2, 3], "a" ++ "b") = (#[1], "ab") := by tally
traced theorem inside_list : [pops 2 #[1, 2, 3], #[]] = [#[1], pops 1 #[4]] := by tally
false_goal example : some (pops 3 (squares 5 #[])) = some #[25, 17] := by tally

-- tables in several parts
traced set_option tally.chunk 20 in theorem parts1 : readWrite 20 (Array.replicate 10 0) 0 = 7 := by tally
traced set_option tally.chunk 3 in theorem parts2 : triN 500 = 125250 := by tally
traced set_option tally.chunk 3 in theorem parts3 : (build 20 1 .leaf).size = 20 := by tally
