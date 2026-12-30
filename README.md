# Tally

`tally` is a Lean 4 tactic that proves closed goals, such as `f a b = v` or `isPrime n = true`, by
computation in the kernel. It needs no kernel changes and no axioms beyond Lean's three standard ones.
It is inspired by HOL4's `cv_compute`.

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

Functions can call each other, use lists, arrays and maps, and be written with `do` and `for`:

```lean
def sieve (n : Nat) : Array Bool := Id.run do
  let mut a := Array.replicate n true
  for i in [2:n] do
    if a[i]! then
      for k in [i : n / i + 1] do
        a := a.set! (i * k) false
  return a

theorem primes_below_500 : ((List.range 500).filter fun i => i ≥ 2 && (sieve 500)[i]!).length = 95 := by tally
```

**Status: early.** Tested with Lean v4.37.1 and v4.38.0-rc2, from the same source.

## Installation

`tally` needs nothing besides Lean. Add it to your project's `lakefile.toml`:

```toml
[[require]]
name = "tally"
git = "https://github.com/pirapira/lean-tally"
rev = "v0.0.1"
```

or to its `lakefile.lean`:

```lean
require tally from git
  "https://github.com/pirapira/lean-tally" @ "v0.0.1"
```

Then run `lake update tally`, and write `import Tally` in your file. If your project uses Lean v4.37.1, run
`lake update --keep-toolchain tally` instead: without the option, Lake moves the project to v4.38.0-rc2.

## Usage

| | |
|---|---|
| `by tally` | proves a closed goal, built from `=`, `<`, `≤`, `∣`, `∧`, `∨`, `¬`, `→`, `↔` and computable functions, or says that it is false |
| `#tally e` | prints the value of `e`, after the kernel has checked it |
| `tally% e` | is a proof of `e = v`, where `v` is the value of `e`; `rw [tally% (f 10)]` replaces `f 10` by its value |
| `conv => rhs; tally` | replaces a term by its value in `conv` mode |
| `tally_def x := e` | defines `x` as the value of `e`, and proves `x.eq : e = x` |

```lean
/-- info: sum 100 0 = 5050 -/
#guard_msgs in #tally sum 100 0

example (x : Nat) (h : x < 5000) : x < sum 100 0 := by rw [tally% (sum 100 0)]; omega
```

`tally [h, …]` uses the equation `h : ∀ x y …, f x y … = …` as the definition of `f`. This helps with
functions that cannot be unfolded, or that have a faster definition. The other forms take
`using [h, …]` at the end.

`set_option trace.tally true` shows how a goal was checked. `set_option tally.maxSteps` limits how
long a computation may run, and a smaller `tally.chunk` uses less memory and more time.

## What it can compute

* **Functions** defined by structural or well-founded recursion, by pattern matching or with
  `partial_fixpoint`; mutual recursion; recursion that is not a tail call; functions as arguments, as in
  `List.map f`, as long as only finitely many different ones come up. Only the equation `f x y = …` is used.
* **Numbers**: `Nat`, `Int`, `Fin n`, `BitVec n`, `UInt8` to `UInt64`, `Char`, with arithmetic,
  comparisons, bitwise operations, `gcd`, `log2` and powers.
* **Data**: `Bool`, `Option`, `Except`, pairs, `List`, `Array`, `String`, and your own enumerations, structures
  and inductive types. Nothing has to be declared about them.
* **Maps**: `Std.TreeMap` and `Std.TreeSet`, except comparing two of them with `=`.
* **Programs** with `do`, `let mut`, `return` and `for`, over lists, arrays and ranges such as `[0:n]`
  and `0...n`, in `Id`, `Option`, `Except` and `StateM`.

For a type with a proof inside, or an operation that `tally` does not know, there are attributes:

* `@[tally_view]` on a function `g : A → T` represents values of `T` by values of `A`;
* `@[tally_rule]` on `theorem : lhs = rhs` replaces `lhs` by `rhs`;
* `@[tally_eqn]` on `theorem : f x y = …` replaces the definition of `f`.

`TallyTest/Types.lean` defines the numbers modulo 7 in this way, at the end.

## How it works

The Lean kernel evaluates `Nat` operations on literals with GMP.

**Loops.** Compiled code (untrusted) runs the loop and packs the value of each argument at every step
into one large `Nat`, for example with 64 bits per step. The kernel then checks all steps together, with
a number of bignum operations that depends on the size of the program, not on the number of steps.
`Tally.trace_sound` proves, once for all programs, that an accepted trace gives the result of the loop.

**Other calls** become tables with one row per different call: the arguments, the result, and a time.
A row may use the results of rows with an earlier time, so rows cannot justify each other in a circle
(`Tally.facts_sound`). The kernel checks a whole table at once, too. The rows that are used have to be
brought to the places where they are needed. This is done by a network of shifts, whose number grows
with the logarithm of the size of the table.

**Data** of recursive types, such as lists and trees, is represented by the numbers of cells in one more
table, in which equal cells are stored once (`Tally.heap_sound`). An array is a tree of cells, so one
write makes about `log n` new ones.

The kernel multiplies two columns bit by bit, over the bits of the smaller factor. If one factor is the
same at every step, such as a modulus, one multiplication is enough. For `/` and `%`, the compiled code
supplies the quotients, and the kernel only checks them. Long traces are checked in parts, to limit
memory use.

**Fallback.** Where this does not apply, the kernel runs goals of the form `f a b = v` step by step, in a
form that it evaluates strictly and without using up the stack. This is much slower, and
`trace.tally` says why it was needed.

## Measurements

One machine, Lean v4.38.0-rc2. Kernel checking time only:

| | HOL4's interpreter code, in Poly/ML | `tally` |
|---|---|---|
| sum loop, 1,000,000 steps | 27 ms | 113 ms |
| Collatz, 215,063 steps | 12.5 ms | 39 ms |

The HOL4 column runs the interpreter from HOL4's kernel by itself (`bench/hol4_exec.sml`), not a full
HOL4 session.

Time for the whole `theorem` command:

| | `tally` | `decide +kernel` |
|---|---|---|
| sum loop, 100,000 steps | 0.04 s | 2.2 s |
| sum loop, 1,000,000 steps | 0.34 s | 28 s |
| `x ↦ (x * 48271 + 11) % 2147483647`, 100,000 steps | 0.06 s | 2.9 s |
| `noDivisor 1000000000039 2`, 999,999 steps | 0.9 s | 42 s |
| `collatzOk 20000 20000`, 1,854,633 steps | 0.6 s | cannot evaluate `partial_fixpoint` |
| `n + f (n - 1)`, depth 30,000 | 0.03 s | 0.4 s |
| xorshift with `UInt32`, 10,000 steps | 0.02 s | 1.2 s |
| array of 8 numbers, 1,000 reads and writes | 0.5 s | 0.4 s |
| array of 100 numbers, 1,000 reads and writes | 0.5 s | 3.4 s |
| the same, 10,000 reads and writes | 2.7 s | 38 s |
| inserting 300 numbers into a search tree | 0.1 s | 0.06 s |
| the same, 3,000 numbers | 0.5 s | 1.7 s |
| SHA-256, 1 block | 1.3 s | 0.3 s |
| SHA-256, 10 blocks | 2.7 s | 3.8 s |
| 1,000 insertions into a `Std.TreeMap` | 2.8 s | 1.4 s |
| the same, 10,000 insertions | 32 s | 23 s |

The definitions are in `TallyTest/`, some with other sizes. The last row needs a higher `maxHeartbeats`.
Long loops gain most. Checking a table has a fixed cost that depends on the size of the program, so for
small computations with large programs `decide +kernel` is faster, and for `Std.TreeMap` it stays faster.
The kernel's own arrays are lists, so there each access takes time proportional to the size of the array.

## Limits

* **Memory.** The numbers that the kernel handles stay in memory while a part is checked. The larger
  examples with arrays and maps above need 2 to 5 GB.
* **Size of proofs.** The trace is stored in the proof, with 4 or 8 bytes per step for each argument and
  each `/` or `%`. That is 16 MB for the first example. Proofs with very long traces are slow to export for
  external checkers, which use decimal numerals.
* `while` and `repeat` loops cannot be evaluated, because Lean has no equation for them. `partial_fixpoint` works.
* `Rat`, `Vector` and other structures with proofs inside use the fallback, unless there is a view for them.
* `Std.HashMap`, `Array.qsort` and `String.splitOn` are not supported, nor are other functions on strings that work
  with positions; use `String.toList`.

## Layout

* `Tally/Lane.lean`, `Prim.lean`, `Net.lean`: arithmetic on packed numbers, and lookup networks
* `Tally/Exp.lean`, `Code.lean`, `Sound.lean`: the checker, and its soundness proof
* `Tally/Types.lean`, `Rules.lean`, `Compile.lean`: from Lean terms to programs for the checker, with proofs
* `Tally/Lib.lean`, `Vec.lean`, `Map.lean`: rules for numbers, arrays, strings and maps
* `Tally/Run.lean`, `Prove.lean`, `Tactic.lean`: running programs, assembling the proof, and the user interface
* `Tally/Force.lean`, `Interp.lean`: the fallback
* `TallyTest/`: tests, including traces that must be rejected
* `scripts/check.sh`: rechecks proofs with other checkers
* `Experiments/`: the first hand-written prototypes

Everything from `Types.lean` on is untrusted: a mistake there can make `tally` fail, but the kernel
checks every proof.

Build and test with `lake build`. `scripts/check.sh` then rechecks the soundness theorems and most test
proofs with `leanchecker`, `leanchecker-paranoid` and `con-leche`, which come with Lean.

## Licence

BSD 3-Clause, see `LICENSE`.

`bench/hol4_exec.sml` contains code copied from HOL4, which has its own BSD licence and copyright
notice, in `bench/LICENSE-HOL4`.
