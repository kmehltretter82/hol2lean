# Translating HOL4 statements and definitions

HOL4 has already checked the proofs of CakeML and Candle. We export only what it proved and translate that to Lean. Proofs in Lean come later and may be written by people or agents. So the statements and definitions have to be right.

[The export script](statementsScript.sml) loads finished theories and writes each stored definition, theorem and axiom to an OpenTheory article. HOL4 attaches no proof to a stored theorem, so the article states it with the `axiom` command. The terms come from HOL4's kernel. Notation and overloading are already resolved.

## What has to be proved

**Statements.** For every source sequent, Lean's kernel checks a certificate that the emitted Lean proposition is the value of the source term, given the meanings of its constants. The translator that emits the proposition is not trusted. [Meaning.lean](../../Hol2Lean/Meaning.lean) defines what a source term denotes, given Lean types for its type operators and a table with a Lean value for each constant. It also proves that a term denotes at most one value. [Statements.lean](../../Hol2Lean/Statements.lean) emits the propositions and their certificates.

**Definitions.** Each HOL4 constant gets a Lean definition, and each HOL4 type a Lean type. For each one we translate HOL4's own characterizing theorem as a statement and prove it in Lean:

| HOL4 source | Obligation in Lean |
| --- | --- |
| `f x = ...`, possibly recursive | Every defining equation holds for the Lean function |
| Datatype | Constructors are injective and distinct, and induction holds |
| Inductive relation | The rules hold, and so does the induction principle |
| Constant given by a specification | The specification holds |

These obligations are never left as `sorry`.

**Theorems.** A translated theorem is stored as a named proposition until it has a proof. Nothing may use it as a fact before then.

## What this gives

HOL4 derives its theorems from these definitions and its logical axioms. An interpretation that satisfies the definitions of every constant involved therefore satisfies the theorems too. An open proposition then means that HOL4 proved it and Lean has not. This argument rests on the soundness of HOL4 and is not itself proved in Lean.

Equations may leave values open, such as the head of an empty list. Any Lean choice that satisfies them is acceptable, and the choice has to be visible in the definition.

A certificate cannot tell whether a HOL4 statement says what its authors intended.

## Result for parmove

One symbol table covers the definitions, the main theorem and the library constants they use. For each fact `n`, the build adds three declarations:

- `n.source` is the term HOL4 exported.
- `n.means` says that this term denotes the emitted Lean proposition.
- `n.holds` says that the term is true under the table. It does not mention the emitted text.

| Module in `Hol2Lean/Parmove` | HOL4 facts proved and certified |
| --- | --- |
| `Library.lean` | 46 about library constants, including the three axioms of `bool` that matter here. Their Lean meanings and proofs are in [Lib.lean](../../Hol2Lean/Lib.lean), shared with Candle |
| `Faithful.lean` | 21 of the 23 stored about the `parmove` definitions |
| `Statement.lean` | `parmove_correct`, from the direct Lean proof |

The two skipped facts, `path_def_primitive` and `pmov_def_primitive`, are HOL4's internal encodings of recursion. The equations and induction principles derived from them are proved. For `MAP`, `LIST_TO_SET`, `UPDATE_LIST`, `I`, numbers, options and pairs, we likewise use the facts HOL4 derives from its internal encodings.

The build fails if a fact has no proof, uses `sorry` or an unexpected axiom, or if the table has a constant without a definition from HOL4. Equality and implication are the exceptions, since HOL4 has no definitions for them.

[The controls](../../Tests/Statements.lean) try three wrong Lean definitions, and Lean proves that HOL4's equation is false for each. They also make the translator emit three wrong texts, which the kernel rejects.

Run `leap build --wfail +Hol2Lean.Parmove.Statement +Tests.Statements`.

## Result for Candle's syntax

`holSyntax` defines Candle's types, terms, substitution, inference rules and theory contexts. The Lean versions were written by hand for the replay of `REFL_thm`. They are now checked against HOL4.

| Module in `Hol2Lean/Candle/Faithful` | Content |
| --- | --- |
| `Table.lean`, `Syntax.lean` | Finite maps, and wrappers where HOL4 takes its arguments in another form, and the symbol table |
| `Library.lean` | 97 HOL4 facts about library constants, proved and certified |
| `Lemmas.lean` | Relations between the Lean definitions and HOL4's forms |
| `Statement.lean` | 120 of the 126 facts stored in `holSyntax`, proved and certified |

The six skipped facts are internal encodings: three of the datatype `update` and three of recursive functions. [Datatype.lean](../../Hol2Lean/Datatype.lean) proves the standard facts for the datatypes `term` and `update`. The type `type` is nested in lists, so its induction and recursion principles have their own proofs.

The comparison found one error in the Lean definitions. For `Abs v t`, HOL4's `INST_CORE` puts the binder `v` in the environment. The Lean version rebuilt a variable from the name and type of `v`. The two differ only if the binder is not a variable, which no well-formed term allows. `REFL_thm` did not reveal it.

[The controls](../../Tests/CandleSyntax.lean) keep that version and prove that HOL4's equation is false for it. They do the same for an order on names that compares lengths first, and for a free-variable test that ignores binders.

Run `leap build --wfail +Hol2Lean.Candle.Faithful.Statement +Tests.CandleSyntax`.

## Generating Candle's syntax

Run `~/.local/bin/leap build --wfail +Tests.CandleDefinitions` from the repository root. This uses the recorded articles and needs no HOL4 build.

The [generator](../../Hol2Lean/Definitions.lean) builds a second interpretation in `Hol2Lean.Candle.Synth`. It reads the same proof-free article, drops the handwritten mappings for the local theory and uses HOL4's signature and equations to construct new declarations. [Model.lean](../../Hol2Lean/Candle/Synth/Model.lean) contains the configuration. The generated definitions enter the environment at elaboration time. Import `Hol2Lean.Candle.Synth.Statement` and inspect, for example, `Hol2Lean.Candle.Synth.h_INST_CORE` and `Hol2Lean.Candle.Synth.Syntax.INST_CORE_def.holds`.

| Source | Generated declarations |
| --- | --- |
| Case equations | Three datatypes with 11 constructors |
| Equations, including the three case functions | 42 constants |
| Introduction rules | Six relations, each defined as the least predicate closed under its rules |
| Specification | One constant, `VARIANT_PRIMES`, selected by classical choice |

All 60 local constants are covered. This excludes the three symbols used only in HOL4's internal representation of `update`. The [checks](../../Hol2Lean/Candle/Synth/Statement.lean) prove and certify the same 120 syntax facts and 97 library facts under the new table. The [termination checks](../../Hol2Lean/Candle/Synth/Termination.lean) add two library definitions and nine termination theorems. Each generated recursive definition with an exported measure uses that measure in `termination_by`. Lean checks the decreases during definition and separately proves the exported conditions, including all five calls of `INST_CORE`.

The [comparison](../../Tests/CandleDefinitions.lean) checks that both interpretations certified identical source terms and proves agreement of `TYPE_SUBST` for every substitution and type after conversion. The tests reject missing well-foundedness, an unmatched termination theorem and an incorrect free-variable predicate in the emitted statement. This leaves room for different choices where HOL4 gives no equation. For example, the generated `dest_var` returns an arbitrary pair on non-variables. There is no general equality theorem for the two models.

**Remaining manual work** includes the library interpretation, datatype order, names for two symbolic constants, special handling of partial equations and specifications, and tactics for the size measures. The [supporting proofs](../../Hol2Lean/Candle/Synth/Facts.lean) handle nested types and fresh names. A proof that renaming preserves size is needed before defining `INST_CORE`. Some [function induction proofs](../../Hol2Lean/Candle/Synth/Induction.lean) and other facts still use theory-specific tactics. Only this theory has been tried with the generator.

## Regenerating the articles

`export.sh HOL_DIRECTORY CAKEML_DIRECTORY OUTPUT_DIRECTORY ARTICLE...` runs the export on built theories and copies the listed articles here. It takes about 20 seconds.

To regenerate just the termination article, use the [termination exporter](terminationScript.sml) with the OpenTheory kernel of the patched HOL4. The local export used the Candle experiment's HOL4 base `b92a6db59ff2b41870fb3481adec0323bdb8803f` with the [save](https://github.com/kmehltretter82/HOL/commit/31eb53dad24f52ed317fecd68956330bd81e6153) and [nested recursion](https://github.com/kmehltretter82/HOL/commit/2603eb59b743312dbdecb91711bbcd0aef0473b1) changes backported. The local backport predates the last check for leftover support constants. Enable `HOLFlags.set_bflag (TotalDefn.save_termination, true)` in the slice's preamble before building `holSyntax`. The exporter requires 126 ordinary facts and nine termination theorems and rejects oracle tags.

```sh
experiments/statements/export.sh HOL_DIRECTORY CAKEML_SLICE OUTPUT_DIRECTORY holSyntaxTermination
```

A fresh export reproduced the article, names and signatures byte for byte. The SHA-256 of `holSyntaxTermination.art` is `23d20c53ae61d2a2b43236106019822bf2d40ea7edd43baf0f730944bd60c2b0`.

## Limits

- `REFL_thm` also uses definitions from `holKernel` and `holKernelProof`, such as the kernel state and its invariant. Those Lean versions have not been checked this way.
- New theories may need additional library meanings, patterns, recursion schemes and proofs. The generator currently supports monomorphic datatypes and natural-number measures of the forms `measure f` and `inv_image (<) f`.
- Still trusted: HOL4, the export script, the reader from article bytes to terms, `Meaning.lean`, and Lean.
- Certificates cover types in `Type`. The emitted theorems are also stated for larger universes.
- Lean does not prove that every HOL4 theorem holds under a table that satisfies the definitions. That step rests on the soundness of HOL's logic.
- The other exported theories have no Lean definitions yet, and the type reader does not accept operators with three arguments.
