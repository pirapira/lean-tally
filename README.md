# Tally

`tally` is a Lean 4 tactic that proves `f a b … = v` by computation in the kernel. It needs no kernel
changes and no axioms beyond Lean's three standard ones. It is inspired by HOL4's `cv_compute`.

```lean
import Tally

def sum (b a : Nat) : Nat := if b = 0 then a else sum (b - 1) (a + b)

theorem sum_1e6 : sum 1000000 0 = 500000500000 := by tally
```

**Status: early.** Tested with Lean v4.38.0-rc2 only.

## How it works

The Lean kernel evaluates `Nat` operations on literals with GMP.

**Trace checking.** Compiled code (untrusted) runs `f` and packs the value of each argument at every
step into one large `Nat`, 64 bits per step. The kernel then checks all steps together with a number
of bignum operations that depends on the size of the program, not on the number of steps.
`Tally.trace_sound` proves, once for all programs, that an accepted trace gives the value of `f`.

This applies when `f`

* is tail-recursive, with `Nat` arguments and a `Nat` result;
* uses only `+`, `-`, multiplication by a constant, `/` and `%` by a power of 2, `if` with `=`, `≠`,
  `<`, `≤`, `>`, `≥`, `¬`, `∧`, `∨`, and `let`;
* keeps every value below `2^63`, also in branches that are not taken.

**Fallback.** For any other `f`, the kernel runs `f` step by step, in a form that it evaluates
strictly and without using up the stack. This is much slower. `set_option trace.tally true`
shows which way was used, and why.

Only the code equation `f x y = …` is used, so `f` may be defined by structural or well-founded
recursion or with `partial_fixpoint`. `tally [h]` takes the equation from `h`.

## Measurements

One machine, Lean v4.38.0-rc2. Kernel checking time only:

| | HOL4's interpreter code, in Poly/ML | `tally`, trace |
|---|---|---|
| sum loop, 1,000,000 steps | 27 ms | 95 ms |
| Collatz, 215,063 steps | 12.5 ms | 50 ms |

Time for the whole `theorem` command, sum loop with 100,000 steps:

| `tally`, trace | `tally`, fallback | `decide +kernel` |
|---|---|---|
| 34 ms | 1.3 s | 2.2 s |

The HOL4 column runs the interpreter from HOL4's kernel by itself (`bench/hol4_exec.sml`), not a full
HOL4 session.

## Limits

* The trace is stored in the proof: 8 bytes per step and argument, so 16 MB for the first example.
* Proofs with very long traces are slow to export for external checkers, which use decimal numerals.
* Lists, pairs, calls to other recursive functions, and products or quotients of two variables use the
  fallback. So do definitions by pattern matching, unless you supply an equation with `if`.

## Layout

* `Tally/Pack.lean`: arithmetic on packed numbers
* `Tally/Lang.lean`: the loop language, the checker, and its soundness proof
* `Tally/Force.lean`: evaluation control for the fallback
* `Tally/Tactic.lean`: the tactic (untrusted)
* `TallyTest/`: tests, including traces that must be rejected
* `Experiments/`: the first hand-written prototypes

Build and test with `lake build`.

## Licence

BSD 3-Clause, see `LICENSE`.

`bench/hol4_exec.sml` contains code copied from HOL4, which has its own BSD licence and copyright
notice, in `bench/LICENSE-HOL4`.
