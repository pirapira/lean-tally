import Tally

/-! Commands for the other test files: they fail unless `tally` reports that it used the expected method. -/

/-- the kernel checked traces -/
macro "traced " c:command : command =>
  `(/-- trace: [tally] checked by trace -/ #guard_msgs (substring := true) in set_option trace.tally true in $c)
/-- there was nothing to trace -/
macro "untraced " c:command : command =>
  `(/-- trace: [tally] evaluated directly, without a trace -/ #guard_msgs in set_option trace.tally true in $c)
/-- the fallback was used -/
macro "stepwise " c:command : command =>
  `(/-- trace: [tally] trace checking does not apply, running step by step -/ #guard_msgs (substring := true) in set_option trace.tally true in $c)
/-- `tally` says that the goal is false -/
macro "false_goal " c:command : command =>
  `(/-- error: `tally` found that the goal is false -/ #guard_msgs (substring := true) in $c)
