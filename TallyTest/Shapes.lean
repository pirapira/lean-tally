import TallyTest.Traced

/-! Which goals are traced (issue 1), and unfolding of definitions that are not recursive (issue 2). -/

def sum (b a : Nat) : Nat := if b = 0 then a else sum (b - 1) (a + b)

-- nothing to trace: this must not be reported as a trace
untraced theorem no_steps : sum 0 7 = 7 := by tally
untraced theorem no_loop : 2 + 2 = 4 := by tally
untraced theorem constructor : (1, some 'a') = (1, some 'a') := by tally
def twice (n : Nat) : Nat := 2 * n
untraced theorem helper_only : twice (twice 5) = 20 := by tally

-- wrappers around a loop; the steps of the loop are in the trace
def tri (n : Nat) : Nat := sum n 0
/-- trace: [tally] checked by trace: 30000 loop steps -/
#guard_msgs in set_option trace.tally true in theorem wrapped : tri 30000 = 450015000 := by tally
def tetra (n : Nat) : Nat := let t := tri n; t + tri (n - 1)
/-- trace: [tally] checked by trace: 1999 loop steps -/
#guard_msgs in set_option trace.tally true in theorem wrapped_twice : tetra 1000 = 1000000 := by tally

-- definitions by structural and mutual recursion, whose equations are matches
def sumS : Nat → Nat → Nat
  | 0, a => a
  | b+1, a => sumS b (a + (b + 1))
traced theorem structural : sumS 1000 0 = 500500 := by tally
mutual
def isEven : Nat → Bool
  | 0 => true
  | n+1 => isOdd n
def isOdd : Nat → Bool
  | 0 => false
  | n+1 => isEven n
end
traced theorem mutual_ok : isEven 1001 = false := by tally
def g (x : Nat) : Nat := x * x % 7
traced theorem range_map_sum : ((List.range 1000).map g).sum = 2001 := by tally

-- helpers in the loop: calling others, with `if`, `let` and `match`, with functions as arguments
def sq (x : Nat) : Nat := x * x
def f (n a : Nat) : Nat := if n = 0 then a else f (n - 1) ((a + sq n) % 1009)
traced theorem helper : f 1000 0 = 805 := by tally
def dist (x y : Nat) : Nat := if x ≤ y then y - x else x - y
def kind (x : Nat) : Nat := match x % 4 with
  | 0 => dist x 10
  | 1 => sq (dist x 5)
  | _ => 1
def on (f : Nat → Nat) (x y : Nat) : Nat := f x + f y
def f2 (n a : Nat) : Nat := if n = 0 then a else f2 (n - 1) ((a + on kind n (n + 1)) % 1009)
traced theorem helpers : f2 1000 0 = 973 := by tally
