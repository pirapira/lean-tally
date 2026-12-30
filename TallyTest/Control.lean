import TallyTest.Traced

/-! `if`, `min` and `max` in arguments, and matching (issue 5). -/

def f (n a : Nat) : Nat := if n = 0 then a else f (n - 1) (if n % 3 = 1 then a + 1 else a)
traced theorem if_ok : f 3000 0 = 1000 := by tally
def g (n a : Nat) : Nat := if n = 0 then a else g (n - 1) (max a (n * 7 % 50))
traced theorem max_ok : g 3000 0 = 49 := by tally
def h : Nat → Nat → Nat
  | 0, a => a
  | n+1, a => h n (a + n)
traced theorem match_ok : h 3000 0 = 4498500 := by tally
def m (n a : Nat) : Nat := match n, a with
  | 0, a => a
  | n+1, 0 => m n 3
  | n+1, 5 => m n 0
  | n+1, a+1 => m n (min (a + 3) 5)
traced theorem match2_ok : m 1000 1 = 3 := by tally

-- a case for everything else, on numbers, enumerations and nested values
inductive Day | mon | tue | wed | thu | fri | sat | sun
def Day.next : Day → Day
  | .mon => .tue | .tue => .wed | .wed => .thu | .thu => .fri | .fri => .sat | .sat => .sun | .sun => .mon
def Day.free (d : Day) : Bool := match d with
  | .sat | .sun => true
  | _ => false
def freeDays (n : Nat) (d : Day) (s : Nat) : Nat := if n = 0 then s else freeDays (n - 1) d.next (if d.free then s + 1 else s)
traced theorem freeDays_ok : freeDays 100 .mon 0 = 28 := by tally
def two (d e : Day) (n : Nat) : Nat := match d, e with
  | .mon, .tue => 1
  | _, .wed => 2
  | .sat, _ => 3
  | _, _ => match n with
    | 0 => 4
    | 5 => 6
    | _ => 7
theorem two_ok : (two .mon .tue 0, two .fri .wed 0, two .sat .mon 0, two .fri .fri 5, two .mon .mon 8) = (1, 2, 3, 6, 7) := by tally
inductive T
  | a (n : Nat)
  | b (x : Bool)
  | c
  | d (t : T)
def T.val (x : T) : Nat := match x with
  | .a n => n
  | .d (.a n) => n + 1
  | _ => 0
theorem val_ok : T.val (.a 3) + T.val (.d (.a 4)) + T.val (.d (.b true)) + T.val .c = 8 := by tally

-- `do` blocks
def loops (n : Nat) : Nat := Id.run do
  let mut s := 0
  for i in [0:n] do
    if i % 5 = 2 then continue
    if s > 1000 then break
    s := s + i
  return s
traced theorem do_ok : loops 100 = 1030 := by tally
def ranges (n k : Nat) : Nat := Id.run do
  let mut s := 0
  if k = 0 then for i in 0...n do s := s + i
  if k = 1 then for i in 3...=n do s := s + i
  if k = 2 then for i in 3<...n do s := s + i
  if k = 3 then for i in 3<...=n do s := s + i
  if k = 4 then for i in *...n do s := s + i
  if k = 5 then for i in *...=n do s := s + i
  return s
traced theorem ranges_ok : (List.range 6).map (ranges 10) = [45, 52, 39, 49, 45, 55] := by tally
theorem ranges_small : (List.range 6).map (ranges 2) = [1, 0, 0, 0, 1, 3] := by tally
theorem range_list : (3...7).toList = [3, 4, 5, 6] := by tally

-- other monads
def noRoot (n : Nat) : Option Nat := do
  let mut s := 0
  for i in 0...n do
    if i * i = 49 then none
    s := s + i
  return s
theorem option_ok : noRoot 7 = some 21 ∧ noRoot 50 = none := by tally
def bounded (n a : Nat) : Except String Nat := do
  if a > 1000 then throw "too large"
  match n with
  | 0 => return a
  | n+1 => bounded n (a + n)
traced theorem except_ok : (bounded 10 0).toOption = some 45 ∧ (bounded 100 0).toOption = none := by tally
def state (n : Nat) : StateM Nat Unit := match n with
  | 0 => pure ()
  | n+1 => do modify (· + n); state n
traced theorem state_ok : ((state 100).run 0).2 = 4950 := by tally
-- loops that use the bounds of the index
def bounds (l : Array Nat) (k : Nat) : Nat := Id.run do
  let mut s := 0
  if k = 0 then for h : i in [0:l.size] do s := s + l[i]
  if k = 1 then for h : i in [1:l.size:2] do s := s + l[i]'(Membership.get_elem_helper h rfl)
  if k = 2 then for h : i in 0...l.size do s := s + l[i]
  if k = 3 then for h : i in 1...<l.size do s := s + l[i]
  if k = 4 then for h : i in *...l.size do s := s + l[i]
  return s
traced theorem bounds_ok : (List.range 5).map (bounds #[1, 20, 300, 4000]) = [4321, 4020, 4321, 4320, 4321] := by tally
def index (l : List Nat) (i s : Nat) : Nat := if h : i < l.length then index l (i + 1) (s * 10 + l[i]) else s
termination_by l.length - i
traced theorem index_ok : index [1, 2, 3, 4, 5] 0 0 = 12345 := by tally
