#!/usr/bin/env bash
# Rechecks the soundness theorems and the proofs that `tally` built in the tests: exports them and runs
# three checkers that come with Lean. `TallyTest/Large.lean` is left out, because exporting its
# million-step traces takes too long, and `Readme.lean` and `Reject.lean`, because they have
# nothing new to check. Run `lake build` first. Needs Lean v4.38.0-rc2 or newer: older
# versions also work, but take minutes to write the large numbers.
set -euo pipefail
cd "$(dirname "$0")/.."
# the checkers are not all in elan's `bin`, so use the toolchain's own
PATH="$(lean --print-prefix)/bin:$PATH"
export LEAN_PATH="$PWD/.lake/build/lib/lean"
out=$(mktemp -d)
trap 'rm -rf "$out"' EXIT

check() {   # name, module, theorems
  local name=$1 module=$2; shift 2
  [ $# -gt 0 ] || { echo "$name: no theorems found"; return 1; }
  # without `LEAN_ABORT_ON_PANIC`, a missing theorem would only be reported, not make the export fail
  LEAN_ABORT_ON_PANIC=1 leanexport "$module" -- "$@" > "$out/$name.ndjson" 2> "$out/$name.log" ||
    { grep -v '^/\|^backtrace\|^leanexport(' "$out/$name.log"; echo "$name: export failed"; return 1; }
  local file="$out/$name.ndjson" failed=0
  leanchecker --silent --from-export "$file" || { echo "$name: rejected by leanchecker"; failed=1; }
  leanchecker-paranoid --silent --from-export "$file" || { echo "$name: rejected by leanchecker-paranoid"; failed=1; }
  con-leche "$file" > "$out/$name.log" 2>&1 || { cat "$out/$name.log"; echo "$name: rejected by con-leche"; failed=1; }
  [ $failed -eq 0 ] || return 1
  echo "$name: $# theorems accepted"
}

pids=()
check soundness Tally Tally.{goal_sound,trace_sound,result_sound,facts_sound,heap_sound,heap_nullary,heap_literal,Valid.gather,Valid.append,fuelFix_eq} & pids+=($!)
for file in TallyTest/*.lean; do
  t=$(basename "$file" .lean)
  case $t in Large|Readme|Reject|Traced) continue;; esac
  # all tests at once would need too much memory
  while [ "$(jobs -rp | wc -l)" -ge "$(nproc)" ]; do sleep 0.1; done
  namespace=$(grep -oP '^namespace \K\S+' "$file" || true)
  mapfile -t names < <(grep -oP '^((un)?traced |stepwise |#guard_msgs in )?(set_option \S+ \S+ in )*theorem \K\S+' "$file" | sed "s/^/${namespace:+$namespace.}/")
  check "$t" "TallyTest.$t" "${names[@]}" & pids+=($!)
done
status=0
for p in "${pids[@]}"; do wait "$p" || status=1; done
exit $status
