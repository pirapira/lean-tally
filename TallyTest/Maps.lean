import TallyTest.Traced
import Std.Data.TreeMap
import Std.Data.TreeSet

/-! `Std.TreeMap` and `Std.TreeSet` (issue 13). -/
open Std

def ins (n : Nat) (m : TreeMap Nat Nat) : TreeMap Nat Nat := if n = 0 then m else ins (n - 1) (m.insert (n * 7919 % 1009) n)
def del (n : Nat) (m : TreeMap Nat Nat) : TreeMap Nat Nat := if n = 0 then m else del (n - 1) (m.erase (n * 2 + 1))
def count (l : List Nat) (m : TreeMap Nat Nat) : TreeMap Nat Nat := match l with
  | [] => m
  | x :: l => count l (m.alter x fun o => some (o.getD 0 + 1))
def words (l : List String) (m : TreeMap String Nat) : TreeMap String Nat := match l with
  | [] => m
  | x :: l => words l (m.insert x (m.getD x 0 + 1))
def squares (n : Nat) (s : TreeSet Nat) : TreeSet Nat := if n = 0 then s else squares (n - 1) (s.insert (n * n % 101))

traced theorem insert_1000 : (ins 1000 ∅).size = 1000 := by tally
traced theorem insert_list : (ins 5 ∅).toList = [(244, 5), (397, 4), (550, 3), (703, 2), (856, 1)] := by tally
false_goal example : (ins 5 ∅).toList = [(244, 5), (397, 4), (550, 3), (703, 2), (856, 2)] := by tally
traced theorem lookup : (ins 100 ∅)[856]? = some 1 ∧ (ins 100 ∅)[856]! = 1 ∧ (ins 100 ∅).getD 3 7 = 7 ∧ (ins 100 ∅).get? 3 = none := by tally
traced theorem member : 856 ∈ ins 100 ∅ ∧ 3 ∉ ins 100 ∅ ∧ (ins 100 ∅).contains 856 ∧ (∅ : TreeMap Nat Nat).isEmpty := by tally
traced theorem erased : (del 300 (ins 100 ∅)).keys.sum = 42715 := by tally
traced theorem counted : (count [1, 2, 1, 3, 1, 2] ∅).toList = [(1, 3), (2, 2), (3, 1)] := by tally
traced theorem altered : ((ins 5 ∅).alter 550 fun _ => none).values = [5, 4, 2, 1] := by tally
traced theorem modified : ((ins 30 ∅).modify 856 (· + 5))[856]? = some 6 := by tally
traced theorem folded : (ins 20 ∅).foldl (fun a k v => a + k * v) 0 = 103732 := by tally
def sumFor (m : TreeMap Nat Nat) : Nat := Id.run do
  let mut s := 0
  for (k, v) in m do s := s + k * v
  return s
traced theorem in_for : sumFor (ins 20 ∅) = 103732 := by tally
traced theorem extremes : (ins 30 ∅).minKey? = some 29 ∧ (ins 30 ∅).maxKey? = some 976 := by tally
traced theorem from_list : (TreeMap.ofList [(3, 4), (1, 2), (3, 5)]).toList = [(1, 2), (3, 5)] := by tally
traced theorem strings : (words ["to", "be", "or", "not", "to", "be"] ∅).toList = [("be", 2), ("not", 1), ("or", 1), ("to", 2)] := by tally
-- another order
def desc (l : List Nat) (m : TreeMap Nat Nat fun a b => compare b a) : TreeMap Nat Nat fun a b => compare b a := match l with
  | [] => m
  | x :: l => desc l (m.insert x (x * x))
traced theorem other_order : (desc [1, 3, 2] ∅).keys = [3, 2, 1] := by tally
-- sets
traced theorem set_ok : (squares 200 ∅).toList.length = 51 ∧ 17 ∈ squares 200 ∅ ∧ 2 ∉ squares 200 ∅ := by tally
theorem set_ofList : (TreeSet.ofList [3, 1, 2, 3]).toList = [1, 2, 3] ∧ ((∅ : TreeSet Nat).insertMany [5, 4, 5]).size = 2 := by tally
