# From HOL4 to reusable Lean theorems

**Project plan · 1 January 2027**

**Goal.** Use Lean to check a proof built by Candle's generated kernel, from
the first declaration to the final sequent. Prove a theorem about **every**
supported sequence of calls. Then show what that theorem means in a model
of HOL, with the assumptions on the model explicit.

**What counts as success.** Under the declared interpretation of the HOL4
symbols, the Lean proposition must express exactly the exported statement.
Lean checks a translation certificate (`.means`) against the source term.
Count a fact as proved only when Lean also checks its proof (`.holds`).
Report the effort separately. In the [parmove comparison](experiments/parmove/),
the direct Lean proof took less work.

Use CakeML's own type system to test whether the translator carries over to
a second development.

## Current roadmap for Candle

- **First Candle release.** Certify 13 inference operations and six operations
  that extend the theory. Prove that their guarantees compose.
- **Research target.** Connect the resulting session theorem to HOL semantics.
- **Reuse beyond Candle.** Use the CakeML pilot to guide the remaining
  generator work.

The [generated kernel](experiments/statements/#generating-candles-monadic-kernel)
now handles two different kinds of correctness proof. [`REFL`](Hol2Lean/Candle/Monadic/Proof/Context.lean)
starts with a term. [`TRANS`](Hol2Lean/Candle/Monadic/Proof/Trans.lean) consumes
two theorems, matches their middle terms up to renaming and merges their
hypotheses. The [proof program](Tests/CandleProof.lean) composes both
operations using the same generated state and derivability relation.

### Progress since the baseline

| Milestone | Checked in Lean | Still open |
| --- | --- | --- |
| [1. Five operations](#1-run-a-proof-through-five-operations) | Done. The [consumer](Tests/CandleProof.lean) proves the exact result, the unchanged state and derivability from the contracts. | |
| [2. Inference interface](#2-cover-the-inference-interface-and-finish-the-prefix) | Done. All 13 contracts and all 131 public facts of the theory are proved, with [accepted and rejected inputs](Tests/CandleRules.lean). | |
| [3. Sessions](#3-prove-preservation-for-complete-sessions) | Done. All six [update contracts](Tests/CandleUpdates.lean) and the [theorem about traces](Hol2Lean/Candle/Monadic/Session.lean), with a [consumer](Tests/CandleSession.lean) for two traces. The [release test](RESULTS.md#statement-translation) passed with only tracked sources. | |
| [4. HOL semantics](#4-connect-derivability-to-hol-semantics) | [Soundness](Hol2Lean/Candle/Semantics/Soundness.lean) of all ten rules, [model extension and consistency](Hol2Lean/Candle/Semantics/Consistency.lean), and their [composition with sessions](Hol2Lean/Candle/Semantics/Sessions.lean). The definitions [agree with HOL4's statements](experiments/statements/#soundness-in-hol), and a [test](Tests/CandleSemantics.lean) interprets the proof from milestone 1. | CakeML's kernel initialization and generated code |

The [coverage report](Tests/StatementCoverage.lean) now counts 137 proofs for
`holKernelProof` and no open statements. Six of the proofs are library
equations. The first [CakeML reuse test](#5-test-reuse-outside-candle) passed.

### Baseline at `eec649f`

| What Lean checks | Current result | Target |
| --- | --- | --- |
| [Generated syntax and kernel](experiments/statements/) | 120 of 126 `holSyntax` facts and 210 of 224 `holKernel` facts proved | Preserve these proofs and the 20 documented internal exclusions |
| [Prefix of `holKernelProof`](experiments/statements/holKernelProof.names) | 23 proved, 41 open, one internal encoding excluded | Prove all 64 public facts |
| [Inference operations][rules] | 2 of 13 correctness theorems certified | All 13, with a successful use of each |
| [Theory-changing operations][updates] | 0 of 6 operation contracts certified | All six, with failure and success tests |
| Proof programs | Individual calls tested | A general preservation theorem and a separate Lean consumer |

At the baseline the coverage report counted **29 proofs** for the
`holKernelProof` table. These comprise the 23 prefix proofs, four library
equations and two operation theorems. The 41 open statements belong to the
prefix alone. The six operations implement five kinds of context update.
[Preservation of theory validity](Hol2Lean/Candle/Monadic/Proof/Extension.lean)
already covers those five kinds. Proving that an operation actually performs
a valid update is the next layer of work.

### 1. Run a proof through five operations

Certify `SYM_thm`, `PROVE_HYP_thm` and `ASSUME_thm`. Reuse
[derived symmetry](Hol2Lean/Candle/Monadic/Proof/Equations.lean) and prove
`term_remove_eq_TERM_REMOVE` alongside [hypothesis union](Hol2Lean/Candle/Monadic/Proof/Hypotheses.lean).
Add a consumer that threads the state through six calls to five distinct
operations. Use the actual returned theorems as inputs to subsequent calls.

For distinct variables `x` and `y` of the same type, let `p` be `x = x`
and `q` be `x = y`. The consumer should check this trace.

| Call | Expected result |
| --- | --- |
| `a ← ASSUME p` and `b ← ASSUME q` | `[p] ⊢ p` and `[q] ⊢ q` |
| `c ← TRANS a b` | `x = y` under the kernel's ordered union of both hypotheses |
| `d ← SYM c` | `y = x` under the same hypotheses |
| `e ← REFL x` | `[] ⊢ p` |
| `PROVE_HYP d e` | `[q] ⊢ y = x` |

**Pass when** Lean proves the exact successful result, the unchanged state
including its oracle, and derivability using the exported contracts. Check
that omitting the last call leaves `p` in the hypotheses. A mismatched
middle term must fail without changing the state. These tests rule out an
implementation that satisfies a success implication by always failing.

### 2. Cover the inference interface and finish the prefix

| Batch | Further operation theorems | What the tests must distinguish |
| --- | --- | --- |
| Application and binding | `MK_COMB`, `ABS`, `BETA` | Compatible types, a binder free in a hypothesis and the kernel's restricted beta rule |
| Propositions and hypotheses | `EQ_MP`, `DEDUCT_ANTISYM_RULE`, `ALPHA_THM` | Discharge, repeated assumptions and alpha-equivalent conclusions |
| Instantiation | `INST`, `INST_TYPE` | Capture avoidance, shadowing and the retry after a type-induced name clash |

For each row, export the original `*_thm` statements and certify them in
[the shared table](Hol2Lean/Candle/Monadic/Proof/Model.lean). Replace repeated
per-theorem export setup with a manifest of theorem names, local lemmas and
source revisions. Keep the existing replay fixture byte-for-byte reproducible.
Retain the stronger success guarantee of `INST_TYPE_thm` for valid inputs.

Close the 41 prefix statements in related groups. Start with destructors
and constructors, including `mk_eq_thm`, then tackle substitution and
instantiation. Before claiming full theory coverage, export the **entire**
pinned [`holKernelProof`][full] theory and independently inventory the
remaining public facts, including the exception lemmas. Reconcile overlapping
exports by theory, name and sequent. Publish any remaining gaps separately.

### 3. Prove preservation for complete sessions

Certify `new_type`, `new_constant`, `new_axiom`, `new_specification`,
`new_basic_definition` and `new_basic_type_definition`. Check the exact
source postcondition for each. Successful calls must establish `STATE` in
the extended context, preserve earlier theorems and justify each returned
theorem. Failed updates must restore the input state. Include a duplicate
name, a bad witness and a successful type definition with both inverse laws.

Define a small language of calls that can reference earlier results. Start
from a valid state and an empty theorem store. Check the term, type and
substitution preconditions of each call. Reject unknown references
and prevent callers from inserting a raw sequent as an established theorem.
Prove by induction on traces that every stored theorem is derivable in the
current context. On failure, identify the failing call and retain the state
after the last successful call.

**Release test.** From a clean checkout, one offline command checks the
recorded exports with Leap and builds a separate consumer. It defines a
constant, uses it in a proof, extends the theory again and reuses the
earlier theorem. Check the exact final sequent, residual hypotheses, context
and oracle. Run a second trace with an explicit axiom and report which
assumption it introduced.

### 4. Connect derivability to HOL semantics

[HOL4's `proves_sound`][sound] is the central research target. Translate
the required definitions from `setSpec`, `holSemantics` and their dependencies.
Start with the semantic rules for reflexivity and equality elimination,
then cover all ten rules of `holSyntax.proves`. Keep `is_set_theory mem` as
an explicit hypothesis throughout.

Compose this result with the trace theorem. A returned sequent should hold
in every model of the final theory under its hypotheses. Separately prove
[model extension][extension] for traces introducing no new axioms. Given an
initial model, obtain a final model agreeing on the original signature.
A trace that admits an arbitrary axiom cannot make that guarantee.

The first semantic demonstration should interpret the five-operation proof
from milestone 1 under its remaining hypothesis `x = y`.
Later, connect the monadic state to [CakeML kernel initialization][init]
and check the generated CakeML code for one operation.
Claims about an executable or a compiler require their own refinement proofs.

### 5. Test reuse outside Candle

A local run of the [HOL4 exporter](experiments/statements/statementsScript.sml)
produced 1,125 named statements across `ast`, `semanticPrimitives`, `evaluate`,
`evaluateProps`, `semantics`, `typeSystem` and `typeSound`. This is a source
inventory. A second export reproduced the seven articles and their name
files byte for byte. The eventual target is [`semantics_type_sound`][typesound],
the original conditional theorem that a well-typed program satisfying the
source invariant cannot produce `Fail`.

**[Store extension pilot][store] passed.** Lean certified
`store_type_extension_refl` and `store_type_extension_trans`, then
`store_type_extension_weakS` under the same 14 mappings. The library
included the definitions of submap and weakening before the freeze.
The [comparison with a direct proof](experiments/statements/#cakeml-store-extension)
records the work and the limits of this result.

**[Store preservation](experiments/statements/#cakeml-store-preservation) passed.**
Lean certified `store_assign_type_sound` and `store_alloc_type_sound`, the value
typing rules, induction and inversion, and weakening. A [consumer](Hol2Lean/CakeML/Trace.lean)
uses both contracts and the three extension laws for arbitrary sequences of
well-typed writes. Its proof preserves previously typed values.

**[Primitive canonical values](Hol2Lean/CakeML/CanonicalProof.lean) passed.**
Lean checked the 12 conclusions of `prim_canonical_values_thm`, including
the contents of locations. This uses the two HOL4 function typing rules.
The remaining expression judgment is a parameter.

The [source proof][typesound] invokes `decs_type_sound`, which uses
`decs_type_sound_no_check`. Its let-declaration case invokes `exp_type_sound`.
The application case of expression soundness invokes [`op_type_sound`][ops],
where the canonical values and store theorems are used. This is one path
through the proof, with further obligations for patterns, clocks, exceptions,
foreign calls, and declarations.

**[Reference expressions](experiments/statements/#reference-expressions) passed.**
A concrete expression judgment and evaluator cover literals, variables, closures,
`let` and the allocation, dereference and assignment operators. The two
[weakening laws](Hol2Lean/CakeML/Expansion.lean) are proved for this model.

**[Function calls and polymorphism](experiments/statements/#function-calls-and-polymorphism) passed.**
The evaluator handles `Opapp` and `Letrec`, consumes the clock on each call and
times out at zero. Lean certified `opapp_type_sound`, type instantiation for
values, and the expression conjunct of `exp_type_sound` for this fragment.
Environments may contain polymorphic entries, and the value restriction governs
generalization.

**[Constructors, conditionals and exceptions](experiments/statements/#constructors-conditionals-and-exceptions) passed.**
The same soundness statement now covers named constructors, tuples, `If`, `Log`
and `Raise`, including the exception branch of the result.

**[Patterns and handlers](experiments/statements/#patterns-and-handlers) passed.**
Lean certified CakeML's pattern typing rules, its matcher, `pat_type_sound` and
both conjuncts of `exp_type_sound`. The fragment now has the complete pattern
language, guards, `Mat`, `Handle` and annotations.

**[Opened modules and shape assertions](experiments/statements/#opened-modules-and-shape-assertions) passed.**
All 16 expression forms are now present. Lean certified HOL4's original
`exp_11`, `exp_distinct`, `exp_induction`, `is_value_def`, `type_e_rules`,
`type_e_ind`, `type_e_cases` and `shape_type_sound`, alongside both conjuncts
of `exp_type_sound` over the complete expression syntax.

**[Collections, strings and equality](experiments/statements/#collections-strings-and-equality) passed.**
Lean certified HOL4's original `op_type_sound` for 35 operators, 31 of them
new. The evaluation state now has the oracle for pointer equality.

**[Arithmetic, comparisons and foreign calls](experiments/statements/#arithmetic-comparisons-and-foreign-calls) passed.**
The operator type now has all 44 operators that CakeML can type, and both
soundness theorems cover them. Floating-point results are unspecified.

Next, prove soundness for declarations and whole programs, in the order given below.

### Cost of whole-program soundness

The target is [`semantics_type_sound`][typesound]. Its HOL4 proof is a short
step from `decs_type_sound`, which covers all nine forms of declaration.
The constants were counted by exporting both theorems with the definitions they
rest on and comparing the result with the certified tables. The proof lines are
those of every theorem named, directly or indirectly, in the HOL4 proof scripts.
Theorems used only through the simplifier's default set are not counted.

| | HOL4 theorems | HOL4 proof lines | Constants to define | Net Lean lines |
| --- | ---: | ---: | ---: | ---: |
| Expression soundness, done | 192 | 4,820 | | 10,147 |
| Declarations and programs | 38 | 1,231 | 59 | 2,000 to 3,000 (estimate) |
| CakeML's initial state | 2 | 70 | 3 | 200 to 300 (estimate) |
| The 15 operators without a type | 0 | 0 | 43 | 1,000 to 1,500 (estimate) |

The Lean lines of the first row are everything in `Hol2Lean/CakeML`: the store
pilot, definitions, proofs and certificates, without tests. They come to 2.1 per
line of HOL4 proof. At that rate, declarations and programs would take about 2,600
lines. For comparison, the two operator batches took 1,825 and 1,762 net lines.
The last estimate is the least certain.

1. **Declarations.** Define the declaration type, the typing rules `type_d` and
   `type_ds`, the clauses of `evaluate_decs` and the program invariant. Another 19
   constants are certified in other tables and can be imported. Use a separate table
   that imports the expression table, so that changes do not rebuild the
   expression proofs.
2. **Soundness of declarations.** Datatype definitions are the largest part,
   since new constructors must extend the constructor typing without clashes.
   Exceptions, modules and local declarations follow. Let-declarations reuse
   `exp_type_sound` and `pat_type_sound`.
3. **Programs.** Define HOL4's lazy lists and least upper bounds of output
   traces for diverging programs. The proof itself does not use them. Then certify
   `semantics_type_sound` and `prim_type_sound_invariants`. Together they apply to
   any well-typed program started in CakeML's initial state.
4. **Operators without a type.** Well-typed programs cannot contain them, so they
   add no cases to the soundness proof. They are still needed for HOL4's exact
   types. `Eval` runs declarations, which makes the expression
   and declaration evaluators mutually recursive.

Steps 1 to 3 give soundness for every well-typed program. Only step 4 makes
the types of the statement the same as in HOL4. IEEE arithmetic, the
parser and the compiler are separate projects and not needed for either.

### How to evaluate each milestone

- Run the [offline checks](experiments/statements/#checking-library-mappings-and-coverage).
  Extend the report with operation coverage and the exact theorem dependencies
  of each consumer. Keep statements with only `.means` separate from proofs
  with `.holds`. Reject unexpected axioms, placeholders and imported targets.
- Preserve the [mapping checks](Hol2Lean/Alignment.lean) from the
  [hol2dk review](experiments/statements/HOL2DK.md). Check imported meanings
  across tables and require proofs for every law of a specification.
- Report original proof replay separately from fresh Lean proofs of HOL4
  statements. Benchmark pruning and splitting on the existing [Candle
  replay](experiments/candle/) using identical final sequents and audited
  dependencies. Report cold and warm runs separately.

[full]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/monadic/holKernelProofScript.sml
[rules]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/monadic/holKernelProofScript.sml#L1945-L2451
[updates]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/monadic/holKernelProofScript.sml#L2584-L3247
[sound]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/semantics/holSoundnessScript.sml#L313
[extension]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/semantics/holExtensionScript.sml#L827
[init]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/ml_kernel/ml_hol_initScript.sml#L14
[store]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L507-L545
[ops]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L700-L1229
[typesound]: https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L3292

---

## Original OpenTheory pilot

The [recorded article](experiments/list-export/hol4/listPilot.art) now replays
offline. [Results and trust boundaries](RESULTS.md) records the measurements
and scope of the soundness theorem. The [standard library replay](experiments/opentheory/)
covers Boolean definitions, functions, natural number theorems, list append
and addition. Conservative type definitions with `defineTypeOp` remain a
separate task for proof replay. The original acceptance criteria follow.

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
