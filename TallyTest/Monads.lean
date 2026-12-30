import TallyTest.Traced

/-! `for` loops in state, reader and exception monads -/
namespace Monads

def sumSt (n : Nat) : StateM Nat Unit := do for i in [0:n] do modify (· + i)
traced theorem range_ok : ((sumSt 100).run 0).2 = 4950 := by tally
def sumSt2 (n : Nat) : StateM Nat Unit := do for i in 0...n do modify (· + i)
traced theorem new_range_ok : ((sumSt2 100).run 0).2 = 4950 := by tally
def sumSt3 (n : Nat) : StateM Nat Nat := do
  let mut k := 1
  for i in [0:n] do
    modify (· + i)
    k := k + 1
  return k
traced theorem value_ok : ((sumSt3 100).run 0) = (101, 4950) := by tally
def sumSt4 (n : Nat) : StateT Nat (Except String) Nat := do
  let mut k := 1
  for i in [0:n] do
    if i > 200 then throw "big"
    modify (· + i)
    k := k + 1
  return k
traced theorem state_except_ok : ((sumSt4 100).run 0).toOption = some (101, 4950) := by tally
traced theorem throws_ok : ((sumSt4 300).run 0).toOption = none := by tally
def rd (n : Nat) : ReaderM Nat Nat := do
  let mut k := 1
  for i in [0:n] do k := k + i * (← read)
  return k
traced theorem reader_ok : ((rd 100).run 2) = 9901 := by tally
def exs (n : Nat) : ExceptT String (StateM Nat) Nat := do
  for i in [0:n] do
    if i > 200 then throw "big"
    modify (· + i)
  get
traced theorem except_state_ok : ((exs 300).run 0).2 = 20100 := by tally
false_goal example : ((sumSt 100).run 0).2 = 4951 := by tally

end Monads
