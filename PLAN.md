# From a HOL4 article to reusable Lean theorems

**Implementation plan · 1 January 2027**

The [checked-in article](experiments/list-export/hol4/listPilot.art) now replays offline.
[Results and trust boundaries](RESULTS.md) records the measurements and scope of the soundness theorem.
The sections below retain the original goals and acceptance criteria. The [standard library replay](experiments/opentheory/) now covers Boolean definitions, functions,
natural number theorems, list append and addition. Conservative type definitions
with `defineTypeOp` remain a separate task for proof replay.

## Current roadmap for Candle

The [statement experiment](experiments/statements/) generates definitions for
`holSyntax` and `holKernel`. Following the [hol2dk review](experiments/statements/HOL2DK.md),
the first two milestones now apply to every statement translation.

1. **Implemented — [shared mapping checks](Hol2Lean/Alignment.lean).** Require
   proved equations, constructor laws, or an explicit set of specification
   theorems. Record primitives and arbitrary choices separately. Check imports
   across theories. The controls reject swapped comparisons, a missing sort law
   and an obligation with a translation certificate but no proof.
2. **Implemented — [coverage report](Tests/StatementCoverage.lean).** Record
   generated definitions, mapping evidence, proved and open statements, excluded
   encodings and axiom dependencies in `.replay/statements.json`. Check the
   partition against each exported name file. [Reproduction commands](experiments/statements/#checking-library-mappings-and-coverage).
3. **In progress — [`holKernelProof`](Hol2Lean/Candle/Monadic/Proof.lean).**
   The pre-`REFL_thm` slice has eight local constants. Of 131 imported names,
   126 were already present in the generated syntax and kernel tables. The
   four additional mappings cover `ALOOKUP`, `list_compare`, `FREES` and
   `VARIANT'`. Only the internal `term_type_def_primitive` needs `WFREC`.
   [Typing.lean](Hol2Lean/Candle/Monadic/Proof/Typing.lean) proves `term_type`,
   `type_of_thm`, `type_of_has_type` and `safe_mk_eq_thm` and shows that
   generated `REFL` returns the expected sequent with the state unchanged.
   [Context.lean](Hol2Lean/Candle/Monadic/Proof/Context.lean) proves
   `theory_ok` for the initial context and every valid extension, covering
   all five update rules. This discharges the premise of `reflDerivable`.
   Lean now certifies the [original `REFL_thm`](experiments/statements/holKernelRefl.names)
   against the generated kernel.
4. **Implemented — [theorem inputs](Hol2Lean/Candle/Monadic/Proof/Trans.lean).**
   Certify `TRANS_thm` and seven supporting facts. The proof derives
   transitivity from `REFL`, `MK_COMB` and `EQ_MP`. It reuses the first
   equality's head, as the generated kernel does. The upstream proof also
   invokes `mk_eq_thm`, which remains among the 41 open prefix statements.
   The [tests](Tests/CandleMonadic.lean) check the order of two distinct
   hypotheses and distinguish renamed binders from different free variables.
5. **Next — reuse the derived rules.** Check `SYM_thm` using the symmetry
   proof from [Equations.lean](Hol2Lean/Candle/Monadic/Proof/Equations.lean).
   For `PROVE_HYP_thm`, prove `term_remove_eq_TERM_REMOVE` and check how
   an assumption is discharged. Keep the replay slice fixed. For the later
   monadic type definition operations, revisit `sort_type_vars_in_term`
   and both sort laws.
6. **Measure replay costs before optimizing.** Benchmark simplification, pruning
   and file splitting on articles with proof bodies. Preserve the final sequents
   and audit dependencies after each transformation.

## What the pilot tells us

The article exports the reversal theorem first, even though its proof uses both
append proofs. Build a shared graph of inferences and identify exports by their
full sequents (hypotheses and conclusion). Replay in dependency order.

| Suggested replay order | Proof line | `thm` line | Distinct inferences | New in this order | Imports |
| --- | ---: | ---: | ---: | ---: | ---: |
| `APPEND_NIL` | 6826 | 7061 | 355 | 355 | 9 |
| `APPEND_ASSOC` | 5568 | 7067 | 402 | 133 | 9 |
| `REVERSE_APPEND` | 7049 | 7055 | 651 | 163 | 10 |

These are structural counts for the [recorded hash](experiments/list-export/check/listPilot.txt).
To reproduce them, assign each inference its one-based input line, preserve
object identity across `def` and `ref`, and follow proof operands from each
`thm`. The two append proofs share 269 inferences. Counting each occurrence
instead, by adding one to the sum of the operand counts at every inference,
gives **158,117,522** for reversal alone. This counts steps in a hypothetical proof tree.
Preserve sharing through proof generation.

## 1. Read the article and reproduce the graph

**First change.** Set up a small Lean 4.36 project using `Init` and
`Lean`. Keep the existing fixture and independent signatures fixed.
Start with a handwritten reflexivity article. Implement the 26 command names
and two literal forms in the fixture, following the [OpenTheory format](https://www.gilith.com/opentheory/article.html).
Keep decoding, stack operations and logical rule checking separate.

- Report the input line, command and expected operand on failure. Reject an
  unknown command, a missing dictionary key and a stack type mismatch.
- Check all 7,067 tokens, maximum stack depth 44, empty final stack, 1,085
  dictionary entries at termination and the table above. Treat these numbers
  as fixture tests only.
- Save a machine-readable inventory of the ten imports, three exports and
  their dependencies. Compare the decoded terms against a reviewed expectation
  derived from the [reference report](experiments/list-export/check/listPilot.txt).
  Keep the raw article hash check separate from semantic comparisons.

## 2. Check HOL inferences and discharge the imports

Implement the eleven inference forms used here. Represent binders explicitly,
compare terms up to renaming of bound variables, and retain every hypothesis.
Test type substitution followed by term substitution, including a case where
two variables would collide. Test abstraction over a variable free in a
hypothesis and a `thm` that drops a hypothesis. Both must fail.

Interpret HOL type variables with `[Nonempty α]`. Start by interpreting HOL
`bool` as Lean `Prop` and test both quantification and equality of predicates.
Import 2 needs a witness of type α to recover a constant truth value
from its universal quantification. Each `axiom` command must resolve to a
proved Lean interpretation of the exact source sequent.

1. Prove imports 1–7 (logic), 8 (list induction) and 10 (append equations).
2. Replay the 488 distinct inferences for the two append theorems. Require
   the source orientation `xs ++ (ys ++ zs) = (xs ++ ys) ++ zs`.
3. Prove import 9 (reverse equations) using the replayed append laws. In
   [Lean 4.36](https://github.com/leanprover/lean4/blob/v4.36.0/src/lean/Init/Data/List/Basic.lean#L647-L657),
   `List.reverse_cons` uses `reverseAux_eq_append`, which uses the built-in
   `append_assoc`. Prove the accumulator identity by induction with the
   replayed laws instead. Audit the helper dependencies for shortcuts.
   A check of axiom names alone would miss this use of a library theorem.
4. Replay the remaining 163 inferences. Removing import 9 should leave both
   append proofs available and block reversal.

## 3. Make the result independently testable

- Generate declarations from checked sequents and their derivations. Use
  [Signatures.lean](experiments/list-export/Signatures.lean) only to check the
  results. Reject a renamed target presented as an import. Allow only
  `propext` and `Quot.sound` in the transitive axiom dependencies of the
  three exports and the downstream example.
- Build the [downstream example](README.md#first-milestone--replay-three-list-theorems-from-a-current-prover)
  by explicit rewrites. Withhold each imported name in turn and check that
  the consumer fails at that reference.
- Automate the [two existing negative controls](experiments/list-export/check/README.md)
  and the new failures above. Check the reason for each rejection.
- Provide one offline command for the committed fixture using `leap build`
  and `leap lean`. Provide a separate full reproduction command that also
  regenerates the HOL4 article and compares the pinned OpenTheory report.
  Record versions, per-theorem dependencies, time and peak memory.

## 4. Decide what to generalize

After all three exports pass, prove soundness of the supported rules and
article machine against an independent HOL interpretation. State precisely
which guarantees start at decoded commands and which cover the input bytes.
Keep the decoder and the mapping to user-facing declarations visible in
the trust analysis.

Then measure coverage on one pinned OpenTheory package. Classify failures by
unsupported command, missing interpretation, proof failure or resource use.
Use those results to choose between supporting new definitions and testing
a HOL Light proof recorder on the same three statements. Keep the existing
HOL4 fixture as a regression test for either direction.
