import TallyTest.Traced

/-! Lists and strings (issue 11). -/

def suml : List Nat → Nat → Nat
  | [], a => a
  | x :: xs, a => suml xs (a + x)
def countdown (n : Nat) (acc : List Nat) : List Nat := if n = 0 then acc else countdown (n - 1) (n :: acc)
traced theorem suml_ok : suml [3, 1, 4, 1, 5, 9, 2, 6] 0 = 31 := by tally
traced theorem suml_countdown : suml (countdown 1000 []) 0 = 500500 := by tally
traced theorem countdown_ok : countdown 5 [] = [1, 2, 3, 4, 5] := by tally
false_goal example : countdown 5 [] = [1, 2, 3, 5, 5] := by tally
false_goal example : countdown 5 [] = [1, 2, 3, 4] := by tally
-- a long literal
def table : List Nat := [331, 970, 154, 404, 666, 49, 74, 840, 548, 96, 374, 596, 59, 931, 519, 219, 38, 88, 444, 428, 71, 246, 92, 564, 434, 60, 846, 579, 126, 970, 228, 645, 642, 596, 970, 63, 590, 599, 406, 50, 999, 226, 47, 570, 879, 136, 296, 429, 147, 553, 120, 584, 315, 573, 835, 698, 185, 105, 595, 584, 654, 192, 381, 99, 560, 729, 64, 577, 61, 633, 210, 508, 696, 544, 437, 795, 321, 476, 599, 945, 464, 370, 306, 254, 813, 184, 715, 798, 249, 83, 588, 307, 537, 506, 896, 351, 746, 459, 294, 623, 74, 120, 524, 428, 168, 775, 350, 155, 955, 500, 431, 40, 985, 684, 79, 782, 571, 586, 808, 896, 837, 321, 348, 711, 358, 608, 508, 593, 816, 467, 70, 860, 95, 967, 276, 485, 713, 680, 66, 62, 748, 718, 317, 662, 591, 697, 841, 456, 291, 733, 395, 908, 684, 355, 23, 963, 472, 363, 172, 625, 119, 505, 60, 223, 786, 294, 132, 756, 253, 407, 400, 938, 892, 508, 82, 170, 459, 411, 562, 284, 904, 140, 838, 440, 884, 563, 285, 723, 425, 367, 699, 905, 389, 980, 236, 154, 84, 180, 154, 237]
traced theorem literal_ok : suml table 0 = 93099 := by tally
def look (n a : Nat) : Nat := if n = 0 then a else look (n - 1) (a + table.getD (n % 200) 0)
traced theorem look_ok : look 300 0 = 137347 := by tally

-- functions of the library
def even (x : Nat) : Bool := x % 2 == 0
traced theorem fold_ok : (List.range 1000).foldl (fun a x => (a * 3 + x) % 1009) 0 = 862 := by tally
traced theorem map_ok : ((List.range 100).map (· * 2)).sum = 9900 := by tally
traced theorem all_ok : (List.range 1000).all (· < 1000) = true := by tally
traced theorem any_ok : (List.range 1000).any (· == 1000) = false := by tally
traced theorem filter_ok : ((List.range 20).filter even).reverse = [18, 16, 14, 12, 10, 8, 6, 4, 2, 0] := by tally
traced theorem zip_ok : ([1, 2, 3].zip ['a', 'b', 'c'] ++ [(4, 'd')]).length = 4 := by tally
traced theorem sort_ok : [3, 1, 2, 9, 5, 7, 7].mergeSort = [1, 2, 3, 5, 7, 7, 9] := by tally
traced theorem flat_ok : ((List.range 4).flatMap fun x => (List.range x).map (x * ·)) = [0, 0, 2, 0, 3, 6] := by tally
traced theorem find_ok : (List.range 100).find? (fun x => x * x > 200) = some 15 := by tally
theorem getElem_ok : [5, 6, 7][1]! = 6 ∧ [5, 6, 7][3]? = none ∧ [5, 6, 7].head? = some 5 := by tally

-- strings
def vowels (s : List Char) (n : Nat) : Nat := match s with
  | [] => n
  | c :: s => vowels s (if c = 'a' || c = 'e' || c = 'i' || c = 'o' || c = 'u' then n + 1 else n)
traced theorem vowels_ok : vowels "the quick brown fox jumps over the lazy dog".toList 0 = 11 := by tally
def rev (s : List Char) (acc : String) : String := match s with
  | [] => acc
  | c :: s => rev s (String.ofList [c] ++ acc)
traced theorem rev_ok : rev "hello".toList "" = "olleh" := by tally
false_goal example : rev "hello".toList "" = "ollah" := by tally
def app (n : Nat) (s : String) : String := if n = 0 then s else app (n - 1) (s.push 'a')
traced theorem app_ok : app 10 "b" = "baaaaaaaaaa" := by tally
theorem order_ok : "abc" < "abd" ∧ ¬ "b" < "a" ∧ "a" ≤ "ab" ∧ max "x" "y" = "y" ∧ compare "a" "b" = .lt := by tally
