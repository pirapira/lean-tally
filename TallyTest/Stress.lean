import Tally
/-! Deeply nested expressions: checking time must not grow exponentially with nesting. -/
set_option trace.tally true
def deep (n a : Nat) : Nat := if n = 0 then a else deep (n - 1) (((((((((((((((((((((((((((((((((((((((((a - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1) - 1 + 1))
/-- trace: [tally] checked by trace -/
#guard_msgs in theorem deep_ok : deep 1000 7 = 7 := by tally
