# hol2lean

hol2lean replays OpenTheory articles in Lean. It checks every inference, links each external sequent to an earlier export or a proved interpretation, and records the axiom dependencies of each declaration. The offline checks cover ten Boolean definitions, extensionality and three HOL4 list theorems. The larger suite checks 171 exports across 11 standard articles.

## Where the project is going

The [statement translator](experiments/statements/) aims to preserve the exact statement exported by HOL4 under an explicit interpretation of its symbols. Lean checks the translation certificate and the proof separately. We report the effort alongside [direct Lean proofs](experiments/parmove/).

The [Candle roadmap](PLAN.md#current-roadmap-for-candle) led to a Lean proof that every theorem returned by a sequence of kernel calls is derivable in the resulting theory and holds in all its models. The [first CakeML test](experiments/statements/#cakeml-store-extension) reuses Candle's finite maps to certify three store extension laws. The third uses the same 14 mappings as the first two.

The [CakeML store proofs](experiments/statements/#cakeml-store-preservation) cover assignment and allocation. Lean checks the original HOL4 statements, all 14 value typing rules and the corresponding induction and case theorems. A [separate consumer](Hol2Lean/CakeML/Trace.lean) proves that a well-typed sequence of writes and allocations succeeds and preserves the types of existing values. The store results work for arbitrary expression and function typing judgments.

For the [canonical-values theorem](experiments/statements/#primitive-canonical-values), Lean defines function typing using CakeML's rules and leaves expression typing as a parameter. The [reference fragment](experiments/statements/#reference-expressions) fills in that parameter for every CakeML expression form—literals, variables, `let`, functions, recursive function groups, function calls, constructors, tuples, conditionals, pattern matching with guards, `raise`, handlers, annotations, `open`, shape assertions, and applications of all 44 primitive operators that CakeML can type. They cover references, collections, strings, arithmetic, comparisons, conversions and foreign calls. Its [evaluator](Hol2Lean/CakeML/Evaluation.lean) runs in Lean. In a matching environment, which may contain polymorphic entries, a well-typed expression returns a value of its type, raises an exception, runs out of clock or is stopped by a foreign call. All four outcomes preserve store typing. The [coverage report](RESULTS.md#cakeml-typing-and-stores) counts 561 proved facts in the selected CakeML articles. Lean proves CakeML's original expression typing, induction, `op_type_sound`, `shape_type_sound` and `exp_type_sound` theorems over the full expression syntax and these operators. The results of floating-point operations are left unspecified. Full program type soundness remains open, with [an estimate of its cost](PLAN.md#cost-of-whole-program-soundness).

## Try it

With the offline Leap 4.36 launcher installed at `~/.local/bin/leap` and Python 3, run this from the repository root.

```sh
python3 scripts/check.py
```

This checks the [two standard articles](experiments/opentheory/) and the [recorded HOL4 article](experiments/list-export/hol4/listPilot.art), builds the reader and proofs, checks the independent signatures, audits dependencies, and runs the positive and negative tests. The command uses only `leap build` and `leap lean` for Lean work. The local launcher sets offline mode and disables stock artifacts on builds. The project needs only Init and Lean.

For example, after building, import the three public declarations. Each takes the element type explicitly and requires a nonempty domain, as in HOL.

```lean
import Hol2Lean

open Hol2Lean

example {α : Type u} [Nonempty α] (xs ys zs : List α) :
    ((xs ++ ys) ++ (zs ++ [])).reverse = (zs.reverse ++ ys.reverse) ++ xs.reverse := by
  rw [APPEND_NIL α zs, REVERSE_APPEND α (xs ++ ys) zs,
      REVERSE_APPEND α xs ys, APPEND_ASSOC α zs.reverse ys.reverse xs.reverse]
```

[This consumer](Tests/Consumer.lean) is part of the test suite. For the full reproduction, install Git, GNU Make, Perl, Poly/ML with `poly` and `polyc`, and a C/C++ toolchain. The following command also fetches and builds the pinned HOL4 and OpenTheory sources, regenerates the article, compares the reference report, runs both reference rejection tests and measures package coverage.

```sh
python3 scripts/check.py --full
```

Use `--coverage` to compare the two standard articles with the reference checker. Run `python3 scripts/check.py --library` to check the larger Boolean, function, natural number, list and addition examples. It fetches the pinned OpenTheory checkout if missing and reports the first blocker in five additional articles. Add `--scale` for a 10,001-step synthetic proof. Runs save the printable HOL4 derivation in `.replay/Generated.lean`, the graph in `.replay/inventory.json`, the summary and timings in `.replay/results.json`, and declaration profiles in `.replay/list-axioms.json`, `.replay/packages.json` and, for the extended run, `.replay/library.json`.

## Generate definitions from HOL4

The [statement translator](experiments/statements/) reads HOL4 articles with proof bodies removed. For Candle's `holSyntax`, it generates three datatypes and 60 constants, then proves the same 120 source facts as the handwritten interpretation. The [comparison test](Tests/CandleDefinitions.lean) also proves that the two type substitution functions agree.

For [Candle's monadic kernel](experiments/statements/#generating-candles-monadic-kernel), the generator builds on that syntax to define three more datatypes and all 138 non-internal constants. Lean checks 210 kernel facts and 28 additional library facts. The [comparison with the handwritten kernel](Hol2Lean/Candle/Monadic/Comparison.lean) covers `type_of`, `safe_mk_eq` and `REFL`, including failure cases.

```sh
~/.local/bin/leap build --wfail +Tests.Statements +Tests.CandleDefinitions +Tests.CandleMonadic +Tests.CandleProof +Tests.CandleRules +Tests.CandleUpdates +Tests.CandleSession +Tests.CandleSemantics +Tests.CakeMLStore +Tests.CakeML +Tests.CakeMLReferences
~/.local/bin/leap lean --offline --no-olean Tests/StatementCoverage.lean
```

The [theory `holKernelProof`](experiments/statements/#starting-holkernelproof) adds eight generated definitions, including the state invariant. Lean proves 131 of its 132 facts. The remaining one is an internal encoding and is excluded.

These include the correctness theorems of [all 13 inference operations](experiments/statements/#certifying-the-inference-operations) and [all six operations that extend the theory](experiments/statements/#certifying-the-theory-updates). A [separate consumer](Tests/CandleProof.lean) runs one proof through five of the certified operations and checks the exact result.

Two further results build on them.

- **[Sessions](experiments/statements/#proof-sessions).** For any list of kernel calls, every returned theorem is derivable in the final theory. A failure names the call that caused it.
- **[Soundness](experiments/statements/#soundness-in-hol).** Every returned theorem holds in all models of the final theory. A session that adds no axioms leaves a consistent theory.

Start with [`REFL_thm`](experiments/statements/#certifying-refl_thm) and [`TRANS_thm`](experiments/statements/#certifying-trans_thm). The proofs cover [all five context updates](Hol2Lean/Candle/Monadic/Proof/Context.lean). For transitivity, Lean checks that the kernel recognizes alpha-equivalent middle terms and merges the hypotheses in the order required by the logic.

The [shared mapping check](Hol2Lean/Alignment.lean) connects each imported operation to its checked Lean definition. The second command writes [the coverage report](experiments/statements/#checking-library-mappings-and-coverage) to `.replay/statements.json`, with the supporting laws for each mapping, proof dependencies, open statements and excluded encodings.

## Check with standard Lean

For an independent check, install the release in [lean-toolchain](lean-toolchain) with [elan](https://github.com/leanprover/elan). Run the two [Leap commands above](#generate-definitions-from-hol4) to produce a fresh report, then run this on the same sources.

```sh
python3 scripts/check_stock.py
```

The [script](scripts/check_stock.py) copies the working versions of Git-tracked files to a temporary directory. Standard Lean builds the list replay, reader tests, statement translations and Candle tests from scratch. Use `--threads 1` on machines with limited memory.

The script compares `.replay/statements-stock.json` with Leap's `.replay/statements.json`, including the symbol mappings, exclusions, operation counts and axioms of each certified fact. The separate [Candle proof replay](#candle-kernel-pilot), Python rejection tests, extended library and stress test remain part of the Leap workflow.

## Candle kernel pilot

The [Candle experiment](experiments/candle/) replays the original HOL4 proof of `holKernelProof.REFL_thm`. It checks that `REFL` preserves the state and that every successful result is derivable. The replay has 8,661 steps and 52 source inputs. Lean supplies proofs of the inputs, including preservation of well-formed theories under all five Candle context updates.

```sh
python3 scripts/check.py --candle
```

Import `Hol2Lean.Candle` for the replay and `Hol2Lean.Candle.Direct` for a separate choice-free proof of the same statement. The [consumer](Tests/Candle.lean) applies the replay in a [context](Tests/CandleContext.lean) that uses all five kinds of updates. This covers one operation of the standard Candle kernel. The project makes no end-to-end soundness claim for the prover or the CakeML compiler.

## Import your own articles

Give the [command-line importer](scripts/replay.py) explicit v6 articles in dependency order. Each file gets a new stack and dictionary. Definitions and checked exports carry over. The following commands illustrate the default policy and a stricter one.

```sh
python3 scripts/replay.py experiments/opentheory/bool-def.art experiments/opentheory/axiom-extensionality.art
python3 scripts/replay.py --no-choice --out .replay/refl Tests/refl.art
```

The importer writes `Replay.lean` and `report.json` under `.replay/import` by default. It checks the generated declarations, audits every inference and export, and checks the standalone source again with Leap. The default allows `Classical.choice` only along paths marked by the HOL choice principle or `select`. The stricter flag rejects any such Lean dependency, including the conditional definition in `bool-def`.

For embedding, [Library.compile](Hol2Lean/Package.lean) accepts a label and article text and returns an extended library and a package. Start with `Library.standard`, which provides proofs for the raw extensionality and selection sequents. The optional [data interpretations](Hol2Lean/Data.lean) add four proved assumptions over Lean inductive types. The HOL4 list fixture uses a separate import table and dependency schedule. The [format notes](experiments/opentheory/) explain generated names and report fields.

[Results and trust boundaries](RESULTS.md) · [Reviewed inventory](experiments/list-export/check/inventory.json) · [Implementation plan](PLAN.md)

## Export experiment

On 21 November 2026, current HOL Light checked all three list statements, but its default kernel lacked the proof-reading functions used by the pinned exporter. Current HOL4 rebuilt the three proof bodies with its OpenTheory logging kernel and wrote a 32,631-byte version 6 article. A clean build reproduced it byte for byte. [HOL Light probe](experiments/list-export/hol-light/) · [HOL4 reproduction command](experiments/list-export/hol4/) · [Raw article](experiments/list-export/hol4/listPilot.art)

The reference checker executed 651 inferences and exported the three expected sequents in their source orientations. All ten external assumptions are listed in its report. Seven concern logic, one gives list induction, and two give the recursion equations for reverse and append. The three exports are disjoint from these assumptions. The Lean reader matches every import and export against a separate [source transcription](Hol2Lean/Reference.lean). [Reference check and inventory](experiments/list-export/check/)

## First milestone — replay three list theorems from a current prover

The original acceptance criteria follow. The pilot used the HOL4 fallback. See [the results](RESULTS.md) for what passed and what is still conditional.

Start with HOL Light's `APPEND_NIL`, `APPEND_ASSOC` and `REVERSE_APPEND`. The source proof of `REVERSE_APPEND` uses the other two, so this fixture exercises reuse within a replayed development. [HOL Light list theory](https://github.com/jrh13/hol-light/blob/1a0c0e6b182cd9e271946ba8d78f7942619f4acb/lists.ml#L157-L169)

Use ordinary Lean `List α`, `++` and `List.reverse` in the first release. Interpret the source list type and operations directly with their Lean counterparts and prove that they satisfy the source definitions. Retain `[Nonempty α]` for each polymorphic HOL type variable. The recorded source statements and independent Lean signatures fix the hypotheses, binders and equality orientations before replay, including `xs ++ (ys ++ zs) = (xs ++ ys) ++ zs`. [Source statements](experiments/list-export/statements.txt) · [Lean signatures](experiments/list-export/Signatures.lean)

1. **Establish that export works.** Pin a current upstream HOL Light revision and an exporter revision. Record the three source statements before running the exporter. Rebuild their proofs with proof logging enabled, collect the article and its dependencies, and check them with the reference OpenTheory tool. Save the commands, revisions and artifact hashes. The documented HOL Light exporter uses a proof-logging snapshot, so compatibility with the pinned prover is the first experiment. If it fails, record the failing step and try the same list identities in current HOL4. [OpenTheory export instructions](https://www.gilith.com/opentheory/faq.html)
2. **Build the smallest reader that covers the fixture.** Pin Lean 4.36 in a Leap workspace. Start with a hand-checkable article proving reflexivity, then inventory the real articles' versions, commands, imported assumptions and exported sequents. Implement the required stack and dictionary operations with source-line diagnostics. Compare the reader's imports and exports with the reference tool. An unknown command or unresolved reference must fail the run. [Article file format](https://www.gilith.com/opentheory/article.html)
3. **Replay the proofs.** Discharge every external source assumption with a kernel-checked Lean proof of its exact interpretation. Keep all three target sequents out of the pre-established import table, including renamed equivalents. Produce each target declaration by replaying its exported derivation. Later steps may use earlier theorems replayed in the same development. Reject a corrupted inference and a missing dependency.
4. **Enforce the axiom policy.** Audit the transitive axiom dependencies of each imported theorem and the consumer. The original policy allowed `Classical.choice`. The [current check](Tests/Audit.lean) permits only `propext` and `Quot.sound`. This also rejects custom axioms, placeholders (`sorryAx`) and axioms introduced by native evaluation, including ones inherited from a dependency. Retain each theorem's audit in the results. [Lean axiom dependencies](https://lean-lang.org/doc/reference/latest/Axioms/)
5. **Demonstrate reuse.** In a separate Lean module, prove `((xs ++ ys) ++ (zs ++ [])).reverse = (zs.reverse ++ ys.reverse) ++ xs.reverse` by explicit rewrites with the three imported declarations. For each negative test, build a module that withholds one imported name but still contains the other two. Require that module to build and the consumer to fail at its reference to the withheld name.

From a clean checkout, one documented command must export, replay, audit and compile the downstream example. Report the outcome of each stage for each theorem. The milestone passes when all three replayed declarations check against the independent signatures, pass the axiom policy and satisfy the positive and negative tests.

## Second milestone — prove what successful replay guarantees

* Specify the HOL interpretation independently of the replay implementation. It must account for nonempty type domains, HOL booleans as both data and propositions, polymorphism, binding and capture-avoiding substitution. Interpret a sequent as its conclusion under **all** of its hypotheses.
* Prove that each supported inference preserves validity and that each definition extends the interpretation correctly. Lift these lemmas to a theorem about the article machine. Given valid interpretations of the imports, successful execution must establish the interpreted sequent of every export.
* Connect that theorem to the declarations Lean users apply. Derive each declaration's type from the checked source sequent and its proof from replay soundness. Check a regression where dropping a hypothesis changes the expected Lean signature.
* Track serialized input separately. State the article-machine theorem over decoded commands and identify the trusted decoder. Claim coverage from article bytes only after proving that successful decoding agrees with the pinned format specification.

## Third milestone — measure coverage and choose the next target

Run the same pipeline on a pinned OpenTheory standard-library package and its dependencies. Publish source, export and kernel-checked theorem counts alongside unsupported commands, unresolved assumptions, elapsed time and peak memory. Choose the next package or prover integration from the observed failures. Use the current-prover fixture as a regression test as coverage grows. [OpenTheory project](https://www.gilith.com/opentheory/)
