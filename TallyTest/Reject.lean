import Tally
open Tally

/-! Things that must fail, and the checker rejecting bad traces that the tactic would never build. -/

def sumR (b a : Nat) : Nat := if b = 0 then a else sumR (b - 1) (a + b)
/-- error: `tally` found that this equation is false
  sumR 100 0 = 5051 -/
#guard_msgs in example : sumR 100 0 = 5051 := by tally

-- hand-made traces for `sumR 3 0`: columns b = 3,2,1,0 and a = 0,3,5,6
def T : Tree Nat := .ite (.eq (.reg 0) (.const 0)) (.ret fun s => s 1)
  (.call [.sub (.reg 0) (.const 1), .add (.reg 1) (.reg 0)])
def col (xs : List Nat) : Nat := xs.foldr (fun x r => x + 18446744073709551616 * r) 0
macro "kernel_true" : tactic => `(tactic| exact (by decide +kernel))
def good := [col [3,2,1,0], col [0,3,5,6]]
example : traceCheck T good [3,0] [0,6] 3 = true := by kernel_true
example : traceCheck T good [3,0] [0,7] 3 = false := by kernel_true                          -- wrong end
example : traceCheck T [col [3,2,1,0], col [0,3,4,6]] [3,0] [0,6] 3 = false := by kernel_true  -- one step
example : traceCheck T [col [3,2,1,0], col [1,4,6,7]] [3,0] [0,7] 3 = false := by kernel_true  -- start
example : traceCheck T [col [3,2,1,0,0], col [0,3,5,6,6]] [3,0] [0,6] 4 = false := by kernel_true  -- runs on
example : traceCheck T [col [3,2,1,0]] [3] [0] 3 = false := by kernel_true                   -- missing column
example : T.outB (fun i => [0,6].getD i 0) 6 = true := by kernel_true
example : T.outB (fun i => [0,6].getD i 0) 7 = false := by kernel_true                       -- wrong result
example : T.outB (fun i => [1,5].getD i 0) 5 = false := by kernel_true                       -- stops early
