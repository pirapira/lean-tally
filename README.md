# Tally

`tally` is a Lean 4 tactic that proves `f a b … = v` by computation in the kernel. It needs no kernel
changes and no axioms beyond Lean's three standard ones. It is inspired by HOL4's `cv_compute`.

```lean
import Tally

def sum (b a : Nat) : Nat := if b = 0 then a else sum (b - 1) (a + b)

theorem sum_1e6 : sum 1000000 0 = 500000500000 := by tally

/-- no number from `d` up to the square root of `n` divides `n` -/
def noDivisor (n d : Nat) : Bool :=
  if n < d * d then true else if d ∣ n then false else noDivisor n (d + 1)
termination_by n + 1 - d
decreasing_by have := Nat.le_mul_self d; omega

theorem noDivisor_1e12 : noDivisor 1000000000039 2 = true := by tally
```

**Status: early.** Tested with Lean v4.37.1 and v4.38.0-rc2, from the same source.

## How it works

The Lean kernel evaluates `Nat` operations on literals with GMP.

**Trace checking.** Compiled code (untrusted) runs `f` and packs the value of each argument at every
step into one large `Nat`, 64 bits per step. The kernel then checks all steps together with a number
of bignum operations that depends on the size of the program, not on the number of steps.
`Tally.trace_sound` proves, once for all programs, that an accepted trace gives the value of `f`.

This applies when `f`

* is tail-recursive with `Nat` arguments. A recursive call under `&&` or `||`, as in
  `check n && f (n - 1)`, counts as a tail call;
* computes the new arguments with `+`, `-`, `*`, `/` and `%`;
* branches with `if`, `bif`, `&&` and `||` on comparisons of such expressions, written as propositions
  (`=`, `<`, `∣`, `∧`, …) or as `Bool`s (`==`, `!=`, `&&`, …);
* keeps every argument and intermediate value below `2^63`.

The result can have any type with decidable equality, such as `Nat`, `Bool`, `Nat × Nat` or
`List Nat`, and can be any expression. The kernel evaluates it once, on the last state.

The kernel multiplies two columns bit by bit, over the bits of the smaller factor. If one factor is the
same at every step, such as a modulus, one multiplication is enough. For `/` and `%`, the compiled code
supplies the quotients, and the kernel only checks them. Long traces are checked in chunks of 65,536
steps (262,144 without such operations), to limit memory use.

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

Other loops, whole `theorem` command. `noDivisor` is defined above, `lcg` is in
`TallyTest/Arith.lean` (here without its third argument), and `collatzOk` is in `TallyTest/Bool.lean`:

| | `tally`, trace | `decide +kernel` |
|---|---|---|
| `check n && f (n - 1)`, 20,000 steps | 12 ms | 507 ms |
| `x ↦ (x * 48271 + 11) % 2147483647`, 100,000 steps | 50 ms | 3.0 s |
| `noDivisor 1000000000039 2`, 999,999 steps | 0.9 s | not measured |
| `collatzOk 20000 20000`, 1,854,633 steps | 0.86 s | cannot evaluate `partial_fixpoint` |

The HOL4 column runs the interpreter from HOL4's kernel by itself (`bench/hol4_exec.sml`), not a full
HOL4 session.

## Limits

* The trace is stored in the proof: 8 bytes per step for each argument and each `/` or `%`, so 16 MB
  for the first example. Division by a constant power of 2 stores nothing.
* Proofs with very long traces are slow to export for external checkers, which use decimal numerals.
* List or pair arguments and calls to other recursive functions inside the loop use the fallback. So do
  definitions by pattern matching, unless you supply an equation with `if`.

## Layout

* `Tally/Pack.lean`: arithmetic on packed numbers
* `Tally/Lang.lean`: the loop language, the checker, and its soundness proof
* `Tally/Norm.lean`: rewriting `Bool` operators to `if`
* `Tally/Force.lean`: evaluation control for the fallback
* `Tally/Tactic.lean`: the tactic (untrusted)
* `TallyTest/`: tests, including traces that must be rejected
* `scripts/check.sh`: rechecks proofs with other checkers
* `Experiments/`: the first hand-written prototypes

Build and test with `lake build`. `scripts/check.sh` then rechecks the soundness theorems and most test
proofs with `leanchecker`, `leanchecker-paranoid` and `con-leche`, which come with Lean.

## Licence

BSD 3-Clause, see `LICENSE`.

`bench/hol4_exec.sml` contains code copied from HOL4, which has its own BSD licence and copyright
notice, in `bench/LICENSE-HOL4`.
