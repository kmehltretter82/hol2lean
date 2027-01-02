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

## Checking library mappings and coverage

Run both commands from the repository root with the recorded articles.

```sh
~/.local/bin/leap build --wfail +Tests.Statements +Tests.CandleDefinitions +Tests.CandleMonadic +Tests.CandleProof +Tests.CandleRules +Tests.CandleUpdates +Tests.CandleSession +Tests.CandleSemantics +Tests.CakeMLStore +Tests.CakeML +Tests.CakeMLReferences +Tests.CakeMLDeclarations
~/.local/bin/leap lean --offline --no-olean Tests/StatementCoverage.lean
```

[Alignment.lean](../../Hol2Lean/Alignment.lean) reads each exported sequent again. It checks the source term, the table named in the translation certificate and the exact type of each proof. A proposition with only a translation certificate is outstanding and cannot justify a mapping. The [Candle rules](../../Hol2Lean/Candle/Mappings.lean) apply to both syntax models.

| Mapping | Required evidence |
| --- | --- |
| Equation | A proof of an equation with the symbol at the head of the left side. For generated functions the check requires the specific equation used to generate the body. |
| Datatype | Each listed law for the constructor family, including induction where available. Each constructor must occur in the evidence. |
| Specification | All listed theorems about the symbol. Each law must have a checked proof under this table. |
| Import | The same HOL4 type scheme and a kernel proof of definitional equality with each supplying table. |
| Parameter | An explicit argument of the interpretation, listed with its role. Closed tables reject these entries. |
| Primitive or arbitrary value | A recorded explanation of the interpretation or choice. |

The [report command](../../Tests/StatementCoverage.lean) writes `.replay/statements.json`. Each entry in `models` contains the generated datatypes and constants, a mapping for each interpreted symbol, and the articles checked under that table. Follow a mapping's `providers` to its originating table and look up its `laws` in the articles' `axiomsByFact`. Those dependencies belong to the full `.holds` certificate, including its interpretation table. The `outstanding` and `excluded` arrays are separate. The command checks these lists and the proved names against each original `.names` file. Counts for different models can overlap.

The choice of laws is subject to review. A proof that an implementation satisfies a specification only determines behavior constrained by those laws.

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

**Remaining manual work** includes the library interpretation, datatype order, names for two symbolic constants, special handling of partial equations and specifications, and tactics for the size measures. The [supporting proofs](../../Hol2Lean/Candle/Synth/Facts.lean) handle nested types and fresh names. A proof that renaming preserves size is needed before defining `INST_CORE`. Some [function induction proofs](../../Hol2Lean/Candle/Synth/Induction.lean) and other facts still use theory-specific tactics.

## Generating Candle's monadic kernel

Run `~/.local/bin/leap build --wfail +Tests.CandleMonadic` from the repository root. The [kernel article](holKernel.art) and [library article](holKernelLibrary.art) contain statements without proofs. Lean constructs the definitions and checks new proofs against the exported terms.

[Model.lean](../../Hol2Lean/Candle/Monadic/Model.lean) reuses the generated syntax. The generator reads the case equations for `thm`, `hol_refs` and `hol_exn` and creates their four constructors. It derives 134 more constants from 131 equation groups. Three groups define mutually recursive pairs operating on types and lists of types. This accounts for all 138 non-internal constants in [the kernel signature](holKernel.tsv).

| Source | Facts proved and certified |
| --- | ---: |
| [Defining equations and datatype facts](../../Hol2Lean/Candle/Monadic/Definitions.lean) | 153 |
| [Function induction principles](../../Hol2Lean/Candle/Monadic/Induction.lean) | 33 |
| [Record laws and other theorems](../../Hol2Lean/Candle/Monadic/Facts.lean) | 24 |
| **Total from `holKernel`** | **210 of 224** |
| [Additional library facts](../../Hol2Lean/Candle/Monadic/Library.lean) | 28 of 28 |

The 14 exclusions are nine facts about HOL4's internal representation of the three datatypes and five primitive encodings of recursive definitions. The derived equations and induction principles are checked.

**Termination.** The ordinary kernel export lacks termination theorems. We supplied ten measure expressions in the configuration, and Lean proves the decreases. For [`variant`](../../Hol2Lean/Candle/Monadic/Recursion.lean), every unsuccessful attempt lengthens the candidate name and the free names in the input give a finite bound. For [`inst_aux`](../../Hol2Lean/Candle/Monadic/Instantiation.lean), renaming a variable preserves the size of the body, so retrying instantiation on that body still decreases the measure. These proofs and the tactics for several groups of facts are specific to this theory.

**Library reuse.** [Alignment.lean](../../Hol2Lean/Candle/Monadic/Alignment.lean) checks that each imported operation has the same type scheme and definitionally equal Lean meaning in every table that certified it. The exception is `ARB`, for which HOL4 leaves the value open and we use `Lib.arb`. For `mllist.sort` we prove that Lean's `List.mergeSort` preserves the elements with multiplicity and sorts under a total transitive relation. These properties leave the order of tied elements open. See [the comparison with hol2dk](HOL2DK.md) for why these distinctions matter.

**Behavior.** [Comparison.lean](../../Hol2Lean/Candle/Monadic/Comparison.lean) proves agreement with the handwritten `typeOf`, `safeMkEq` and `REFL` after converting the generated syntax. Both versions leave their states unchanged and return corresponding results, including exceptions, for every input. For a well-formed term in a valid standard context, `REFL_sound` proves that a successful result is derivable in the handwritten model. The [tests](../../Tests/CandleMonadic.lean) check the source terms, reject a swap of strict and non-strict string comparison, exercise oracle updates and keep the direct comparison proofs free of classical choice.

To inspect the difference between a checked equation and a correctness theorem, use the following after building.

```lean
import Hol2Lean.Candle.Monadic.Comparison

open Hol2Lean.Candle.Monadic
#check Facts.REFL_def.holds
#check REFL_agrees
#check REFL_sound
#print axioms REFL_sound
```

## Starting holKernelProof

[Model.lean](../../Hol2Lean/Candle/Monadic/Proof/Model.lean) reads [the 65 facts](holKernelProof.names) stored in the Candle replay slice. The [preparation script](../candle/prepare.py) stops this theory just before `REFL_thm`, which is replayed separately. This slice is a prefix of the upstream theory and supplies the definitions.

Statements and proofs use [the complete theory](holKernelComplete.names) with 132 facts. [The tests](../../Tests/CandleMonadic.lean) check that its sequents match the 65 prefix facts and the separate exports of `REFL_thm` and `TRANS_thm`. [Two more library equations](holKernelExtraLibrary.names) justify `LIST_REL` and `DISJOINT`, which only occur after the prefix.

The generator defines `TYPE`, `TERM`, `CONTEXT`, `THM`, `STATE`, `lift_tm`, `sequent_ok_syn` and `term_type`. The table reuses the generated syntax and kernel, distinguishing the syntax operation `INST` on types and terms from the kernel operation `INST` on theorems. The additional library article supplies the equations for association-list lookup, list comparison, free variables and fresh names. We reuse the generated `frees` and `variant` for the latter two after checking the corresponding equations from `holSyntaxExtra`. This makes `frees_thm` and `variant_eq` reflexive in this model.

[Proof.lean](../../Hol2Lean/Candle/Monadic/Proof.lean) proves **131 of the 132 facts**. The remaining one, `term_type_def_primitive`, is excluded because it uses HOL4's internal `WFREC` encoding. The model's total of 137 proofs includes six library equations.

| Part of the theory | Proved |
| --- | ---: |
| Prefix | 64 |
| Inference operations | 13 |
| Operations that extend the theory | 6 |
| Other facts after the prefix, mostly about the `Clash` exception | 48 |

[Typing.lean](../../Hol2Lean/Candle/Monadic/Proof/Typing.lean) first proves that all five kinds of updates preserve the original bindings for function types, Booleans and equality. Induction on the generated typing rules then relates the three ways to inspect a term's type.

| Certified HOL4 fact | Result in the generated model |
| --- | --- |
| `term_type` | On a valid term in a valid context, the total inspector agrees with `typeof` and returns a valid type. |
| `type_of_thm` | Monadic inspection succeeds with that type and leaves the state unchanged. |
| `type_of_has_type` | A successful inspection of a valid input returns its assigned type. |
| `safe_mk_eq_thm` | Given valid operands of the same type and a valid state, equality construction preserves the state, cannot fail and produces the expected valid term. |

## Certifying REFL_thm

[The statement export](holKernelRefl.art) contains just the original `REFL_thm` from the separate `candleRefl` theory. Its sequent must match [the independent transcription](../../Hol2Lean/Candle/Source.lean) used for the proof replay. The statement translator proves it under the same table as the prefix, with `REFL` imported from the generated kernel.

1. [Transport.lean](../../Hol2Lean/Candle/Monadic/Transport.lean) proves that converting a generated term to the handwritten syntax preserves and reflects typing. [Substitution.lean](../../Hol2Lean/Candle/Monadic/Proof/Substitution.lean) and [Inst.lean](../../Hol2Lean/Candle/Monadic/Proof/Inst.lean) prove agreement on well-formed terms, including renaming to avoid capture. These results let us reuse the handwritten typing lemmas.
2. [Sequents.lean](../../Hol2Lean/Candle/Monadic/Proof/Sequents.lean) proves by induction on the ten generated inference rules that the hypotheses and conclusion are well-formed Boolean terms. This supplies the typing information needed for witnesses in definitions.
3. [Extension.lean](../../Hol2Lean/Candle/Monadic/Proof/Extension.lean) checks the initial theory and shows that updates preserve existing declarations and axioms. [Definitions.lean](../../Hol2Lean/Candle/Monadic/Proof/Definitions.lean) handles constant specifications and type definitions, including the types of both new constants and both inverse laws.
4. [Context.lean](../../Hol2Lean/Candle/Monadic/Proof/Context.lean) derives `theory_ok` from `CONTEXT`. Given `TERM`, `STATE` and a run of `REFL`, `reflDerivable` uses that result and the generated reflexivity rule to prove that the state is unchanged and any successful result satisfies `THM`.

The [consumer test](../../Tests/CandleMonadic.lean) uses `reflResult` to identify the exact sequent returned for `(λx. x) x` in the initial state with any oracle. It applies the certified theorem to prove derivability and checks that the conclusion has Boolean type. A second example adds that equality as an axiom, updates the state and applies `REFL` to the formula in the extended theory. The generated proof is independent of the replay and the `REFL_sound` comparison.

```lean
import Hol2Lean.Candle.Monadic.Proof

open Hol2Lean.Candle.Monadic.Proof
#check contextTheoryOk
#check Facts.REFL_thm
#check Facts.REFL_thm.holds
#print axioms Facts.REFL_thm.holds
```

## Certifying TRANS_thm

[The second export](holKernelTrans.art) takes two derivable theorems and a valid state. For any run of `TRANS`, the state is unchanged and every successful result is derivable. The [tests](../../Tests/CandleMonadic.lean) compare the sequent to [an independent transcription](../../Hol2Lean/Candle/Source.lean).

| Certified prefix facts | Role |
| --- | --- |
| `THM`, `TERM` | Extract valid terms from a derivation and inspect the component terms. |
| `aconv_thm` | [Alpha.lean](../../Hol2Lean/Candle/Monadic/Proof/Alpha.lean) proves that the kernel's test on valid terms agrees with the logic's alpha-equivalence relation. |
| `type_cmp_thm`, `term_cmp_thm` | [Compare.lean](../../Hol2Lean/Candle/Monadic/Proof/Compare.lean) relates the executable comparisons to the generated strict orders. |
| `orda_eq_ORDA`, `term_union_eq_TERM_UNION` | [Hypotheses.lean](../../Hol2Lean/Candle/Monadic/Proof/Hypotheses.lean) shows that the kernel and the logic merge hypothesis lists identically, even when comparing terms under binders. |

[Equations.lean](../../Hol2Lean/Candle/Monadic/Proof/Equations.lean) derives symmetry and transitivity from the generated rules. Given `x = m` and `n = z`, it first derives `(m = z) = (x = z)` from the left premise. Applying `EQ_MP` to the right premise then merges the hypotheses in the required order, provided `m` and `n` are alpha-equivalent.

[Trans.lean](../../Hol2Lean/Candle/Monadic/Proof/Trans.lean) checks the kernel's pattern matches and failure branches. The implementation retains the first equality's head. Its type is forced by the equality declaration and the typing of its first operand. This lets the Lean proof bypass the auxiliary call to `mk_eq_thm` in the HOL4 proof.

The positive test derives `f = g` from the two assumptions `f = (λx. x)` and `(λy. y) = g`, checking that both appear in the expected order. A negative test chains `x = x` and `y = y` for different free variables and checks the exact exception and unchanged state.

## Certifying the inference operations

The other eleven contracts follow the pattern of `TRANS_thm`. For any run from a valid state, the state is unchanged and a successful result is derivable. [Trans.lean](../../Hol2Lean/Candle/Monadic/Proof/Trans.lean) calls this property `Safe` and proves that it holds for failures, guarded branches and sequences of operations.

| Operations | Main step of the proof |
| --- | --- |
| `SYM`, `ASSUME` | [BasicRules.lean](../../Hol2Lean/Candle/Monadic/Proof/BasicRules.lean) uses the derived symmetry rule and the type check on the assumption. |
| `PROVE_HYP` | [Discharge.lean](../../Hol2Lean/Candle/Monadic/Proof/Discharge.lean) derives the cut from `DEDUCT_ANTISYM` and `EQ_MP`, then weakens the result to the kernel's exact hypotheses. |
| `MK_COMB`, `ABS`, `BETA` | [Rules.lean](../../Hol2Lean/Candle/Monadic/Proof/Rules.lean) matches the equations and function types, which HOL4 compiles to tests on bytes. |
| `EQ_MP`, `DEDUCT_ANTISYM_RULE`, `ALPHA_THM` | The same file relates the kernel's alpha-equivalence tests to the logic. `ALPHA_THM` also needs weakening. |
| `INST` | [Subst.lean](../../Hol2Lean/Candle/Monadic/Proof/Subst.lean) shows that the kernel's substitution equals `VSUBST`, although it avoids copying and collects the names to avoid from the free variables. |
| `INST_TYPE` | [TypeInst.lean](../../Hol2Lean/Candle/Monadic/Proof/TypeInst.lean) shows that the kernel computes `INST_CORE`, including the retry after a `Clash`. The contract also promises success on valid inputs. |

Alpha-equivalent hypotheses need care. Both the kernel and the logic keep a single representative, and the choice is visible in the result. [Order.lean](../../Hol2Lean/Candle/Monadic/Proof/Order.lean) proves that comparison is a linear order up to alpha-equivalence. [Merge.lean](../../Hol2Lean/Candle/Monadic/Proof/Merge.lean) uses this to determine the merged list.

**A proof program.** [CandleProof.lean](../../Tests/CandleProof.lean) passes returned theorems and states through six calls. With `p` for `x = x` and `q` for `x = y`, it runs `ASSUME p`, `ASSUME q`, `TRANS`, `SYM`, `REFL x` and `PROVE_HYP`. In every valid state the result is exactly `[q] ⊢ y = x` and the state is unchanged, provided that `x` and `y` have the same type and are not alpha-equivalent. Without the last two calls `p` stays among the hypotheses. If the middle terms differ, `TRANS` raises its exception and the program stops in the same state. Derivability follows from the five exported contracts and the composition lemma. The build checks that the proof uses no other theorem about the kernel.

**Individual operations.** [CandleRules.lean](../../Tests/CandleRules.lean) runs the last six operations in the table on one input each accepts and one it must reject. The rejected inputs include a bound variable that is free in a hypothesis, a redex applied to a different variable and a missing hypothesis.

## Certifying the theory updates

`new_type`, `new_constant`, `new_axiom`, `new_specification`, `new_basic_definition` and `new_basic_type_definition` change the theory. Each contract says that a successful call leaves a valid state in an extended context, and that the returned theorems are derivable there. A failed call leaves the state unchanged.

- [Grow.lean](../../Hol2Lean/Candle/Monadic/Proof/Grow.lean) proves that a valid update keeps every derivable sequent.
- [Updates.lean](../../Hol2Lean/Candle/Monadic/Proof/Updates.lean) handles the two definition rules. [Names.lean](../../Hol2Lean/Candle/Monadic/Proof/Names.lean) shows that the kernel and the specification sort type variables in the same way.
- [Exact.lean](../../Hol2Lean/Candle/Monadic/Proof/Exact.lean) computes the exact results on valid inputs and the failures on a name that is already taken.

[CandleUpdates.lean](../../Tests/CandleUpdates.lean) runs `INST`, `INST_TYPE` and the updates on accepted and rejected inputs. They cover capture, shadowing, duplicate names, a bad witness and a type definition with both inverse laws.

## Proof sessions

[Session.lean](../../Hol2Lean/Candle/Monadic/Session.lean) defines a language with one call for each of the 19 operations. A call refers to earlier theorems by position, so a caller cannot present a sequent that the kernel did not return. Terms, types and substitutions are checked against the current context.

| Theorem | Guarantee for any list of calls from a valid session |
| --- | --- |
| `run_sound` | Every stored theorem is derivable in the final theory. |
| `run_valid` | The final state is valid, the theory only grows, the oracle is unchanged and the new axioms are exactly those that the completed calls requested. |
| `run_keeps` | A reference to an earlier theorem keeps its meaning. |
| `run_stops` | A failure names the first call that fails and leaves the session as it was before that call. |

[CandleSession.lean](../../Tests/CandleSession.lean) defines a constant, uses it in a proof, adds a type and then reuses the earlier theorem. A second trace admits `x = y` as an axiom and reports it. Other traces fail on an unknown reference, an undeclared constant and a duplicate type.

## Soundness in HOL

[The semantics](../../Hol2Lean/Candle/Semantics/) interprets types as nonempty sets and terms as their elements. Membership is an arbitrary relation `mem`. Theorems that depend on its laws take `IsSetTheory mem` as an explicit premise, as in HOL4. [Consistency.lean](../../Hol2Lean/Candle/Semantics/Consistency.lean) shows that the premise can be met, using finite sets coded as natural numbers.

| Theorem | Result |
| --- | --- |
| [`provesSound`](../../Hol2Lean/Candle/Semantics/Soundness.lean) | Every derivable sequent holds in every model of its theory. The proof covers all ten inference rules. |
| [`extendsSound`](../../Hol2Lean/Candle/Semantics/Consistency.lean) | A model grows along any extension without new axioms and keeps the meaning of the old names. |
| `initialModel`, `consistent` | The initial theory has a model. Its extensions without axioms are consistent, with no premise about sets. |
| [`runSound`](../../Hol2Lean/Candle/Semantics/Sessions.lean) | Every theorem returned by a session holds in every model of the final theory. |
| `runModel`, `runConsistent` | A session without axioms extends any model of the initial theory and leaves a consistent theory. |

[CandleSemantics.lean](../../Tests/CandleSemantics.lean) reads the sequent from the proof program in an arbitrary model. It then shows that `y = x` does not follow without the hypothesis, and that the theory with `x = y` as an axiom has no model. For the first session it proves that the defined constant `id` denotes the identity function.

**Comparison with HOL4.** The definitions were written by hand from the HOL4 sources, then checked against an export of the original theories. [Source.lean](../../Hol2Lean/Candle/Semantics/Source.lean) maps each HOL4 constant to its Lean definition. [Statement.lean](../../Hol2Lean/Candle/Semantics/Statement.lean) proves the exported statements under that mapping, so a definition with a different meaning fails to build.

| Export | Content | Proved |
| --- | --- | ---: |
| [setSpec](setSpec.names) | The whole theory of sets | 71 of 72 |
| [holSemantics](holSemantics.names) | The whole semantics of types, terms and theories | 18 of 18 |
| [holSoundness](holSoundness.names) | The whole soundness theory: each rule and `proves_sound` | 11 of 11 |
| [holSemanticsModels](holSemanticsModels.names), [holExtension](holExtension.names) | Agreement on a signature, the theory updates and `extends_consistent` | 8 of 8 |
| [holConsistency](holConsistency.names) | The initial model and `min_hol_consistent` | 4 of 4 |
| [holSemanticsLibrary](holSemanticsLibrary.names) | Four library equations | 4 of 4 |

The exception is `axiom_of_choice`. HOL4 stores it with a hypothesis outside the formula, which the statement format does not support. `choiceFunction` in [Tuples.lean](../../Hol2Lean/Candle/Semantics/Tuples.lean) proves the same result. The later theorems in `holConsistency` concern contexts with the axioms of extensionality, choice and infinity. They are not exported.

## CakeML store extension

The [source laws](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L507-L545) hold for arbitrary finite maps. An extension adds a map of fresh bindings by left-biased union. For each key, at least one of the two lookups must return `NONE`. This condition prevents an update from changing an existing binding.

1. [Store.lean](../../Hol2Lean/CakeML/Store.lean) uses [Candle's finite maps](../../Hol2Lean/Candle/Faithful/Table.lean). It certifies four [library laws](storeLibrary.names) and the [definition and first two theorems](storeExtension.names). Reflexivity uses the empty map. Transitivity combines the two batches of fresh bindings.
2. The table has 14 mappings. Nine are checked against Candle's handwritten table. The other five have explicit laws for option case analysis, union, submap, weakening and store extension. The [definition of weakening](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/weakeningScript.sml#L19-L21) and the lookup characterization of submap were included up front. The first two theorems alone do not use those symbols.
3. [WeakS.lean](../../Hol2Lean/CakeML/WeakS.lean) audits the table before proving the [third statement](storeWeakS.art). It rejects any new or changed signature, uses the imported table unchanged, then compares every mapping and its supporting laws with the first audit. The proof uses freshness to show that a key already bound in the old map is absent from the added map. Thus `store_type_extension old new` implies `weakS new old`.

The [tests](../../Tests/CakeMLStore.lean) check the three signatures, reject reversed weakening on a strict extension and rule out overwriting a binding. To run just this experiment offline, use `~/.local/bin/leap build --wfail +Tests.CakeMLStore`. The full coverage report lists eight proofs under `cakeMLStore`, with no exclusions or open statements.

| Leap check | Added mappings | Lean lines | Elapsed (s) | Peak (MiB) |
| --- | ---: | ---: | ---: | ---: |
| Initial library, definition and first two proofs | 14 including 9 imports | 83 | 0.699 | 588.9 |
| Third export with both mapping audits | 0 | 29 | 0.450 | 593.5 |
| [Direct proof](../../Tests/CakeMLStoreDirect.lean) on the same definitions | 0 | 8 | 0.224 | 430.9 |

Both versions use the same two lines of proof. The direct file imports only the initial module and states the proposition by hand. The additional lines in the translated version read the article, check the freeze and produce certificates. Counts omit comments and blank lines. Times are medians of three `leap lean --offline --no-olean` runs under fresh module names with cached imports, rotating the order. Memory is the highest child peak RSS from `wait4`. All nine measurements passed. During development the initial module had one syntax error and six deliberate unfinished-goal checks. The third export had one unfinished-goal check and the direct proof passed on the first attempt.

This tests reuse of a prepared vocabulary. A control restricts the reader to the ten symbols from the initial extension article. That table reads the first two laws but rejects the third with `unknown constant HOL4.weakening.weakS`. The next experiment adds concrete operations with a separate table so this comparison stays reproducible.

## CakeML store preservation

[The two original contracts](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L547-L619) talk about a list of cells, a finite map of their types and a constructor table. The store is well typed when the list and the map cover exactly the same addresses and each cell has its recorded type. Lean checks the following results from the [article](storeSound.art).

- `store_assign_type_sound` guarantees a successful write to an existing address when the new cell has the recorded type. The original store typing still works.
- `store_alloc_type_sound` guarantees a successful allocation with an extended map and a new address of the requested type. The exported statement retains the premise `ctMap_ok`. The [underlying proof](../../Hol2Lean/CakeML/Preservation.lean) also works without that premise.

Run `~/.local/bin/leap build --wfail +Tests.CakeML` to check this part offline. The [consumer](../../Hol2Lean/CakeML/Trace.lean) uses both contracts and all three store-extension laws. Its static check tracks the next address and the type map. Execution sees only the cells. The proof uses agreement of the two domains to show that the existential map returned by allocation is exactly the update predicted by the static check. This result is a Lean corollary and does not add to the count of HOL4 facts.

### Interpretations and coverage

| Table | HOL4 facts | What Lean checks |
| --- | ---: | --- |
| [cakeMLOperations](../../Hol2Lean/CakeML/Operations.lean) | 64 | References, arrays, byte arrays, thunks, store operations, stamps, types and substitution |
| [cakeMLEnvironment](../../Hol2Lean/CakeML/EnvironmentProof.lean) | 62 | Namespaces with independent module, name and value types, literal values, typing contexts and environments |
| [cakeMLTyping](../../Hol2Lean/CakeML/Certificates.lean) | 38 | Value and cell typing, store invariants, fixed-context weakening, assignment and allocation |
| [cakeMLWeakening](../../Hol2Lean/CakeML/Certificates.lean) | 1 | General weakening of value typing, including adding type variables |
| [cakeMLCanonical](../../Hol2Lean/CakeML/CanonicalProof.lean) | 9 | Function typing rules and cases, recursive lookup, and the 12 conclusions of the primitive canonical-values theorem |

[Value typing](../../Hol2Lean/CakeML/ValueTyping.lean) is the least relation closed under the [14 HOL4 rules](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundInvariantsScript.sml#L186-L253). Its introduction rules, induction principle and case equation each have an independent certificate. The [induction principle for values](../../Hol2Lean/CakeML/ValueInduction.lean) also reaches captured values through nested namespaces, including shadowed bindings.

The [static model](../../Hol2Lean/CakeML/Values.lean) supplies a nonempty expression type and two relations, `type_e` and `type_funs`. Both appear as parameters in the report. Assignment and allocation are proved for every choice of those relations. Only the broader `type_v_weakening` theorem needs the two laws in `Expansion`. These say that a closure body or a group of recursive functions typable with zero type variables remains typable when binders are added under the stated environment conditions. The audit checks that forgetting the extra laws gives exactly the earlier meanings for every shared symbol.

[Tests](../../Tests/CakeML.lean) exercise captured environments, recursive closures, references to previously allocated cells, failed writes and thunk transitions. A negative test rejects a vector whose element type has a free variable even when that variable would be in scope for the surrounding value. Thunks have operational rules but no cell typing rule in this source theory. The general lookup lemma `readTyped` is proved directly in Lean. HOL4's `store_lookup_type_sound` appears inside a comment in the pinned source.

### Primitive canonical values

The [canonical-values theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L98-L136) states, for example, that a value of integer type is an integer literal. At reference type it gives a location, a successful lookup and a value of the element type. This needs more information than the store proofs. An arbitrary `type_funs` could assign integer type to a recursive closure.

[Functions.lean](../../Hol2Lean/CakeML/Functions.lean) interprets the [two clauses of function typing](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/typeSystemScript.sml#L889-L899) by induction on the list of functions. The expression type and `type_e` remain arbitrary. The [HOL4 projection](functionTypingScript.sml) saves the two rules and the case equation from the mutual expression judgments. Lean verifies those facts and the four [lookup theorems](cakeFunctionLookup.names) before certifying the original conjunction. The [proof](../../Hol2Lean/CakeML/Canonical.lean) uses constructor table validity to exclude ordinary constructors at these primitive types. Exception stamps have their own type number and are treated separately.

These are new Lean proofs of selected HOL4 statements. The next section supplies a concrete expression judgment and leads to [`semantics_type_sound`](#declarations-and-whole-programs).

## Reference expressions

[The evaluator](../../Hol2Lean/CakeML/Evaluation.lean) runs all 16 expression forms of CakeML: literals, variables, functions, `let` bindings, recursive function groups, constructors, tuples, conditionals, matches, `Raise`, handlers, annotations, `Open`, `Assert` and applications of all 59 operators. It also runs [declarations and whole programs](#declarations-and-whole-programs). The evaluation state has all eight fields of HOL4's state. The subsections follow the order in which the model grew.

[The HOL4 script](referenceFragmentScript.sml) derives two statements about the reference operations from the pinned source proofs. The original CakeML sources are unchanged. Lean proves both statements again, using the [concrete expression and operator typing rules](../../Hol2Lean/CakeML/Expressions.lean). The [certificates](../../Hol2Lean/CakeML/ReferenceSound.lean) check the HOL4 conclusions under this restricted interpretation.

| Certificate | Scope and conclusion |
| --- | --- |
| `ref_op_sound` | [Operator soundness](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L700-L718) for the three reference operations. The statement retains the original reversed operand order and result cases. |
| `ref_evaluate_sound` | [Expression-list soundness](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L1764-L1785) at zero type binders, starting in an empty local context with monomorphic visible environment entries. Given typed inputs, matching environments and the constructor and store invariants, the output has an extended store typing, preserves both stamp counters, excludes a type-error abort and types every returned value. |

[The Lean proof](../../Hol2Lean/CakeML/EvalSound.lean) also shows that the foreign state is preserved. `callFreeSound` adds that expressions without calls, matches or `Raise` return successfully at the same clock. Both results use the syntax restriction. The exported HOL4 expression theorem still allows other errors. The exported contracts assume `good_ctMap`. An [eight-entry constructor table](../../Hol2Lean/CakeML/InitialConstructors.lean) witnesses this stronger condition.

The agreement check instantiates the earlier store typing table at `Ref.staticModel` and the function typing table at `Ref.expressions`. It checks every shared mapping by definitional equality. The coverage report records both instances. `type_e`, `type_es` and `evaluate` have checked laws in this table. [Expansion.lean](../../Hol2Lean/CakeML/Expansion.lean) proves both binder weakening laws using stability of variable lookup and induction on typing. The general theorems remain available for other models.

### Function calls and polymorphism

[A second script](callFragmentScript.sml) takes its soundness statements directly from CakeML's theories. It adds equations for `Opapp`, `Letrec` and the clock.

| Certificate | Scope and conclusion |
| --- | --- |
| `opapp_type_sound` | [The original theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L441-L453). A well-typed function value and argument give a body that is typable in a matching environment. |
| `value_instantiation` | [`type_subst`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSysPropsScript.sml#L2422), the theorem that a value with open type variables also has every well-formed instance of its type. |
| `expression_type_sound` | The [first conjunct of `exp_type_sound`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L1764-L1786) with its environment, binder count, result and clock left general. |

At this stage the syntax and operators are those of the fragment. The sections below complete them and [add the second conjunct](#patterns-and-handlers). The HOL4 statement allows a value, an exception, a timeout or a foreign abort, and excludes type errors. In this fragment Lean proves that a foreign abort cannot occur.

A call evaluates its operands from right to left, checks the closure, then tests the clock. At zero it times out and keeps the effects of the operands. Otherwise it consumes one tick and enters the body. The Lean evaluator recurses on the clock behind a guard. [Clock.lean](../../Hol2Lean/CakeML/Clock.lean) proves that the clock never increases, also for ill-typed programs, so the guard is never reached and the HOL4 equations hold.

Environment entries may be polymorphic. As in CakeML's type system, only syntactic values may be generalized. [Instantiation.lean](../../Hol2Lean/CakeML/Instantiation.lean) proves substitution for expression typing, and [ValueSubstitution.lean](../../Hol2Lean/CakeML/ValueSubstitution.lean) extends it to all 14 value typing rules.

### Constructors, conditionals and exceptions

[The third script](dataFragmentScript.sml) exports the clauses for `Con`, `If`, `Log` and `Raise` from CakeML's typing and evaluation rules, together with the definitions of [`do_con_check`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/semanticPrimitivesScript.sml#L283-L288), [`build_conv`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/semanticPrimitivesScript.sml#L342-L350), [`do_log` and `do_if`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/semanticPrimitivesScript.sml#L1731-L1742). These 23 facts justify a wider interpretation of the same symbols. `expression_type_sound` is unchanged as a statement and is now proved for the larger language.

- **Constructors.** The evaluator checks the name and arity before it runs the arguments. A matching constructor environment guarantees both checks. Constructor applications and tuples may be generalized when all arguments are values.
- **Conditionals.** HOL4 compares a value with the two Boolean constructors. Values contain closures, whose equality cannot be computed, so the Lean evaluator inspects the constructor stamp. [Runtime.lean](../../Hol2Lean/CakeML/Runtime.lean) proves the two tests equivalent. The soundness proof now needs the Boolean part of `good_ctMap` in addition to `ctMap_ok`. It shows that [only `True` and `False`](../../Hol2Lean/CakeML/Booleans.lean) have the Boolean type.
- **Exceptions.** `Raise` ends the surrounding evaluation with a value of type `exn`. The store changes made before it are kept and remain well typed.

### Patterns and handlers

[The fourth script](matchFragmentScript.sml) adds the clauses for `Mat`, `Handle`, `Tannot`, `Lannot` and `evaluate_match`. The other statements come straight from CakeML's theories, including the definition of the matcher [`pmatch`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/semanticPrimitivesScript.sml#L409-L462) and the [pattern typing rules](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/typeSystemScript.sml#L620-L707) with their induction and case theorems.

| Certificate | Scope and conclusion |
| --- | --- |
| `pat_type_sound` | [The original theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L1317-L1343). A well-typed pattern either does not match or binds values of the expected types. It never reports a type error. |
| `exp_type_sound` | [The original theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L1764-L1809) with both conjuncts, for expression lists and for the rows of a match. |

The patterns and source types are complete datatypes. With `Open` and `Assert` added [below](#opened-modules-and-shape-assertions), the expression type is also complete. The operator type gets its last constructors [at the end](#operators-without-a-type).

- **Matching.** Or-patterns may bind their names in different orders. The [matcher](../../Hol2Lean/CakeML/Matching.lean) then reorders the bindings of the right side. All patterns are checked before the first row is tried, and the remaining ones again after a guard that returned false, since the guard may have changed the store.
- **Words.** HOL4 words are functions into `bool`, which a Lean program cannot compare. The theorems cover word and floating-point literals in patterns, but running such a comparison does not terminate. All other patterns run.
- **Handlers.** A handler tries its rows only on an exception and raises it again if none applies. Timeouts pass through.
- **Annotations.** A type annotation in a pattern or expression must be closed, so it is unaffected by type substitution.

### Opened modules and shape assertions

[The fifth script](openFragmentScript.sml) adds only the two evaluation clauses for `Open` and `Assert`. The remaining 36 facts come straight from CakeML's theories: `nsOpen_def`, the complete datatypes `word_size`, `prim_type`, `shape_assert` and `exp` (including `exp_11`, `exp_distinct` and `exp_induction`), [`type_shape`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/typeSystemScript.sml#L708-L723), `is_value_def`, the complete mutual expression typing relation `type_e_rules`, `type_e_ind` and `type_e_cases`, [`check_shape`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/semanticPrimitivesScript.sml#L1019-L1035), [`open_dec_env`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/semanticPrimitivesScript.sml#L1782) and [`shape_type_sound`](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L1721-L1736).

| Certificate | Scope and conclusion |
| --- | --- |
| `shape_type_sound` | [The original theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L1721-L1736) for both single shapes and shape lists. Any well-typed value passes `check_shape` for every shape implied by its type. |
| `exp_induction`, `type_e_rules`, `type_e_ind`, `type_e_cases` | CakeML's original expression datatype and typing theorems replace the per-form specification clauses in the [mapping audit](../../Hol2Lean/CakeML/References.lean). |

- **Opening modules.** Opening prepends the selected module's value, constructor and type-abbreviation namespaces to the environment and hides shadowed local variables with `tveMask` while preserving all type binders. Empty paths fail. [Opening.lean](../../Hol2Lean/CakeML/Opening.lean) proves lookup and module agreement for the masked context.
- **Shape assertions.** `Assert` evaluates its operand and checks `check_shape` against the returned value, aborting with a type error on mismatch. [ShapeSound.lean](../../Hol2Lean/CakeML/ShapeSound.lean) proves canonical forms for lists and primitive types under `ctMap_ok`, `ctMap_has_bools` and `ctMap_has_lists`, and shows constructor shape checks match `pmatch` with wildcard arguments.

### Collections, strings and equality

[The sixth script](opsFragmentScript.sml) states typing and evaluation clauses for 31 more operators: list append, `ConfigGC`, both kinds of equality and the operations on vectors, arrays, strings and byte arrays. The helper functions come straight from CakeML's theories, among them `do_eq_def`, `copy_array_def` and `vs_to_string_def`.

| Certificate | Scope and conclusion |
| --- | --- |
| `op_type_sound` | [The original theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L700-L718). A well-typed application of any operator except `Opapp` and `PtrEq` succeeds. It extends the store typing and returns a value of the expected type or raises a typed exception. |
| `ops_type_op`, `ops_do_app_*` | The clauses of `type_op` and `do_app` for the new operators, for arguments of any shape. |
| `ops_evaluate_ptreq` | The evaluation clause for `PtrEq`. |

- **Bounds.** An index or a length outside the collection raises `Subscript`. HOL4's `Num` maps a negative number to its absolute value, so the Lean model uses `Int.natAbs`.
- **Pointer equality.** `PtrEq` returns true only if the values are structurally equal and the oracle agrees. Each use consumes one answer.
- **Running.** The evaluator runs the new operators except where it must compare two words or two references. HOL4 words are functions into `bool`, and a reference carries a proposition, so such a comparison does not terminate. This affects equality on these values and both byte-array scans. The theorems cover these cases.

### Arithmetic, comparisons and foreign calls

[The seventh script](primFragmentScript.sml) adds the last nine operators that CakeML can type: `Arith`, `Test`, `FromTo`, `PolyCompare`, `FFI`, `Aw8subBit`, `Aw8updateBit`, `CopyStrAw8` and `CopyAw8Str`. The 156 statements include HOL4's definitions of words, integer bit operations and foreign calls. `op_type_sound` and `exp_type_sound` now hold for these operators too.

| Certificate | Scope and conclusion |
| --- | --- |
| `do_arith_def`, `do_test_def`, `do_conversion_def`, `do_compare_def` | The original definitions of arithmetic, comparisons, conversions and structural comparison at every primitive type. |
| `call_FFI_def` | A foreign call asks the oracle. The reply updates the byte array and the event log, or stops the program. |
| `prim_type_op`, `prim_do_app`, `prim_do_app_bytes` | The clauses of `type_op` and `do_app` for the nine operators, for arguments of any shape. |
| `prim_evaluate_app` | The evaluation clause for applying them. |

- **Operators.** These nine complete the 44 operators with a typing rule. The [other 15](#operators-without-a-type) follow below.
- **Words.** [Words.lean](../../Hol2Lean/CakeML/Words.lean) follows HOL4, where a word is a function from a finite index type into `bool`. Lean checks the index laws and the definitions of 14 word operations. HOL4 treats an infinite index type as having one element, and so does the model.
- **Floating point.** HOL4 computes `fp64_add` and 13 similar functions by rounding real numbers. Lean uses [one unspecified value](../../Hol2Lean/CakeML/Primitives.lean) that supplies all 14. The audit marks them as arbitrary. The theorems hold for any choice, and no IEEE law was checked.
- **Foreign calls.** An oracle may end the program. `op_type_sound` then promises nothing about the value, as in HOL4.
- **Running.** Integer, character and string operations and foreign calls run in Lean. Operations that inspect the bits of a word or the result of a floating-point operation do not terminate there. The theorems cover them.

### Declarations and whole programs

[The main script](statementsScript.sml) exports 73 more statements in 12 articles, all of them straight from CakeML's theories. They have [their own table](../../Hol2Lean/CakeML/ProgramTable.lean), which imports everything about types, values and expressions from the table above.

| Certificate | Scope and conclusion |
| --- | --- |
| `type_d_rules`, `type_d_ind`, `type_d_cases` | [The typing rules](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/typeSystemScript.sml#L937-L1042) for all nine forms of declaration, with induction and cases. |
| `evaluate_decs_def` | [The evaluator](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/evaluateScript.sml#L262-L334) for declarations. |
| `decs_type_sound` | [The original theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L3259-L3280). Well-typed declarations return values of their types, raise a typed exception, run out of clock or are stopped by a foreign call. |
| `semantics_type_sound` | [The original theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/typeSoundScript.sml#L3292-L3297). `Fail` is never the behaviour of a well-typed program, whatever the oracles for pointer equality and `Eval` answer. |
| `prim_type_sound_invariants` | [The original theorem](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/proofs/primSemEnvScript.sml#L15-L22). CakeML's initial state satisfies the invariant that `semantics_type_sound` assumes. |

- **Datatypes.** A definition numbers its types and constructors. The [proof](../../Hol2Lean/CakeML/DatatypeSound.lean) shows that the new numbers clash with no earlier ones, so values created before keep their types.
- **Modules and local declarations.** A module puts a path in front of its names. The first part of a `local` declaration is visible only in the second. The [proof](../../Hol2Lean/CakeML/DeclarationSound.lean) follows the typing rules and uses the soundness theorems for expressions and patterns at each `val`.
- **Behaviour.** [HOL4](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/semanticsScript.sml#L44-L80) runs a program with every clock. If the clock always runs out, the program diverges, and its trace is the least upper bound of the traces of all runs. Such a trace can be infinite. HOL4 uses lazy lists for this, and [Lean](../../Hol2Lean/CakeML/Programs.lean) uses functions from positions to elements. Lean proves HOL4's law that every way to produce elements gives exactly one lazy list.
- **Initial state.** CakeML evaluates six declarations before a program. They define four exceptions, Booleans and lists. Lean runs them and [gets the state](../../Hol2Lean/CakeML/InitialSound.lean) that HOL4 states in `prim_sem_env_eq`. `programsSafe` in the same file combines the last two theorems of the table.
- **Not covered.** The theorem starts with a syntax tree and a typing derivation. CakeML's parser, type inference and compiler are separate.

### Operators without a type

CakeML has no typing rule for 15 operators: eight unchecked accesses, `XorAw8Str_unsafe`, `AallocFixed`, `UnsafeIndexArith`, `UnsafeIndexTest`, `ThunkOp`, `Eval` and `Env_id`. Well-typed programs do not contain them, so they add no case to the soundness proofs. But HOL4's theorems quantify over them. Another 37 statements in four articles add them to the same table.

| Certificate | Scope and conclusion |
| --- | --- |
| `op_11`, `op_distinct`, `op_induction` | [The operator type](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/astScript.sml#L82-L164) with its 59 constructors. |
| `type_op_def`, `do_app_def` | The complete definitions of [operator typing](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/typeSystemScript.sml#L466-L529) and [operator application](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/semanticPrimitivesScript.sml#L1261-L1728). |
| `evaluate_def` | [The complete evaluator](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/semantics/evaluateScript.sml#L76-L260) for expressions and matches. |

With these, the types in `semantics_type_sound` have exactly the constructors and fields that they have in HOL4, and Lean has proved the laws that say so.

- **`Eval`.** This operator decodes a value to declarations and runs them. HOL4's evaluators for expressions and declarations are therefore mutually recursive. The [Lean evaluator](../../Hol2Lean/CakeML/Evaluation.lean) for declarations takes the one for expressions as an argument, so one recursion on the clock is enough.
- **Thunks.** A location carries a proposition that says whether equality may compare it. Lean cannot compute it, so a program that forces or updates a thunk does not terminate when Lean runs it. The theorems cover thunks, and the tests prove their results.
- **Proofs.** [OperatorProof.lean](../../Hol2Lean/CakeML/OperatorProof.lean) derives the definitions from the clauses certified for the typed operators. A small tactic handles the different order of the case distinctions.
- **Left out.** HOL4's induction principles for the evaluators are not exported. The Lean proofs use induction on the clock and the syntax.

### Running the programs

```sh
~/.local/bin/leap build --wfail +Tests.CakeMLReferences +Tests.CakeMLDeclarations
```

[The expression tests](../../Tests/CakeMLReferences.lean) run the evaluator and use the exported contracts. For a reference `r` initially containing 1, the assignment below reads the right operand before evaluating the left operand, so the final write restores 1. Evaluating the left operand first would leave 7.

```sml
let val r = ref 1 in
  (let val _ = r := 7 in r end) := !r;
  !r
end
```

The [runtime operations](../../Hol2Lean/CakeML/Runtime.lean) use decidable equality on names and inspect the old cell before writing. Lean proves they agree with the general lookup and assignment functions. The [mapping audit](../../Hol2Lean/CakeML/References.lean) checks 379 statements in 47 articles, including negative cases for malformed operands.

[The program tests](../../Tests/CakeMLDeclarations.lean) run declarations from CakeML's initial state. They cover shadowing, modules, local declarations, datatypes that reuse a name, unchecked accesses and `Eval` with its environments and failures. One program defines a polymorphic tree, an exception and a module with a hidden reference. Lean proves that it is well typed, applies the two theorems above to it and computes its result. Another program sends the same byte forever. Lean proves that this infinite trace is its only behaviour. The [second audit](../../Hol2Lean/CakeML/ProgramReferences.lean) checks 110 statements in 16 articles.

## Regenerating the articles

`export.sh HOL_DIRECTORY CAKEML_DIRECTORY OUTPUT_DIRECTORY ARTICLE...` runs the export on built theories and copies the listed articles here.

For the monadic kernel and its proof slice, use the ordinary HOL4 build with the [Candle experiment's source revisions](../candle/#reproduce-the-export). Use the slice from [prepare.py](../candle/prepare.py), which ends `holKernelProof` before `REFL_thm` and places the original theorem and proof in `candleRefl`. The same script places `TRANS_thm` and its five local lemmas in `candleTrans`. Build the ancestors listed in [statementsScript.sml](statementsScript.sml). The export reported zero unexpected oracle tags for all six articles.

```sh
experiments/statements/export.sh HOL_DIRECTORY CAKEML_SLICE OUTPUT_DIRECTORY holKernel holKernelLibrary holKernelProof holKernelProofLibrary holKernelRefl holKernelTrans
```

The same built slice supplies `typeSound` and `weakening`. Both runs reported zero unexpected oracle tags for the store articles. The articles, name files and signatures reproduced byte for byte.

```sh
experiments/statements/export.sh HOL_DIRECTORY CAKEML_SLICE OUTPUT_DIRECTORY storeLibrary storeExtension storeWeakS \
  storeOpsLibrary thunkMode storeOps storeTypes storeInvariants storeWeakening valueWeakening storeSound \
  valueLibrary cakeNamespace cakeLiteral cakeTypeEnv cakeSemEnv cakeValue cakeValueTyping environmentSets \
  cakeFunctions cakeFunctionLookup cakeCanonical \
  refBindings refSyntax refTyping refResults refPrimitives refEvaluation \
  refConstructors refSoundness refArithmetic refReject \
  callSyntax callRuntime callEvaluation callSoundness \
  dataSyntax dataTyping dataRuntime dataEvaluation \
  matchLibrary matchPatterns matchSyntax matchPatternTyping \
  matchTyping matchRuntime matchEvaluation matchSoundness \
  openLibrary openNamespace openSyntax openTyping \
  openRuntime openEvaluation openSoundness \
  opsLibrary opsSyntax opsTyping opsRuntime opsEvaluation opsSoundness \
  primLibrary primWords primBits primSyntax primTyping primForeign primRuntime primEvaluation \
  progLibrary progSyntax progStates progTyping progRuntime progEvaluation \
  progInvariants progDeclarations progBehaviour progSemantics progSoundness progInitial \
  fullOperators fullTyping fullRuntime fullEvaluation
```

List every article of a group in one run. Object numbers in a file continue from the article before it, so a changed article renumbers the later ones.

The complete theory has its own script. It copies a slice built by `prepare.py`, restores the upstream proof script, runs Holmake and writes to a new directory. [The manifest](kernel.json) pins both revisions and the script's hash.

```sh
python3 -B experiments/statements/kernel.py PREPARED_SLICE NEW_OUTPUT_DIRECTORY
```

The semantics also has its own script and [manifest](semantics.json). It builds the eight semantic theories in a private copy of the slice. Use `--only` to export fewer articles.

```sh
python3 -B experiments/statements/semantics.py PREPARED_SLICE NEW_OUTPUT_DIRECTORY
```

To regenerate just the termination article, use the [termination exporter](terminationScript.sml) with the OpenTheory kernel of the patched HOL4. The local export used the Candle experiment's HOL4 base `b92a6db59ff2b41870fb3481adec0323bdb8803f` with the [save](https://github.com/kmehltretter82/HOL/commit/31eb53dad24f52ed317fecd68956330bd81e6153) and [nested recursion](https://github.com/kmehltretter82/HOL/commit/2603eb59b743312dbdecb91711bbcd0aef0473b1) changes backported. The local backport predates the last check for leftover support constants. Enable `HOLFlags.set_bflag (TotalDefn.save_termination, true)` in the slice's preamble before building `holSyntax`. The exporter requires 126 ordinary facts and nine termination theorems and rejects oracle tags.

```sh
experiments/statements/export.sh HOL_DIRECTORY CAKEML_SLICE OUTPUT_DIRECTORY holSyntaxTermination
```

A fresh export reproduced the article, names and signatures byte for byte. The SHA-256 of `holSyntaxTermination.art` is `23d20c53ae61d2a2b43236106019822bf2d40ea7edd43baf0f730944bd60c2b0`.

## Limits

- Agreement for three operations leaves the rest of the handwritten kernel unexamined. The contracts concern the generated kernel.
- The theorems are about the kernel's monadic functions as HOL4 defines them. They do not cover CakeML's initialization of the kernel or its compiled code.
- New theories may need additional library meanings, patterns, recursion schemes and proofs. The generator currently supports monomorphic datatypes and natural-number measures of the forms `measure f` and `inv_image (<) f`.
- Still trusted: HOL4, the export script, the reader from article bytes to terms, `Meaning.lean`, and Lean.
- Certificates cover types in `Type`. The emitted theorems are also stated for larger universes.
- Lean does not prove that every HOL4 theorem holds under a table that satisfies the definitions. That step rests on the soundness of HOL's logic.
- The reader accepts type operators with up to three arguments. For mutual recursion the generator currently expects one equation per function and no joint HOL4 termination theorem.
