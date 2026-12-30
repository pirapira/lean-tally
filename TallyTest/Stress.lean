import TallyTest.Traced
/-! Deeply nested expressions: checking time must not grow exponentially with nesting. -/
def deep (n a : Nat) : Nat := if n = 0 then a else deep (n - 1) (((((((((((((((((((((((((((((((((((((((((a - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1))
traced theorem deep_ok : deep 1000 7 = 7 := by tally

/-! The size of the program must not grow exponentially either. -/
-- 24 independent case distinctions in one step
def many (n a : Nat) : Nat := if n = 0 then a else
  let f (k a : Nat) : Nat := if (a + n) % k = 1 then a + 1 else a
  many (n - 1) (f 2 (f 3 (f 4 (f 5 (f 6 (f 7 (f 8 (f 9 (f 10 (f 11 (f 12 (f 13 (f 2 (f 3 (f 4 (f 5 (f 6 (f 7 (f 8 (f 9 (f 10 (f 11 (f 12 (f 13 a))))))))))))))))))))))))
traced theorem many_ok : many 100 7 = 107 := by tally
-- a helper that takes a list apart, twelve times in one step
def hd (l : List Nat) : Nat := match l with | [] => 1 | x :: _ => x
def heads (n : Nat) (l : List Nat) : List Nat := if n = 0 then l else
  heads (n - 1) ([hd l + hd l.tail + hd l + hd l.tail + hd l + hd l.tail + hd l + hd l.tail + hd l + hd l.tail + hd l + hd l.tail, n])
traced theorem heads_ok : heads 3 [] = [552, 1] := by tally
