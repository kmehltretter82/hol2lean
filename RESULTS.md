# OpenTheory and HOL4 replay

**2 January 2027 · Apple silicon · Leap 4.36-0.20 (`22b9cc423b`, Lean 4.36.0) · Poly/ML 5.9.2**

[Run the checks](README.md#try-it) · [Proof graph and assumptions](experiments/list-export/check/inventory.json) · [Independent OpenTheory report](experiments/list-export/check/listPilot.txt)

## What passed

The [standard library run](#standard-library-coverage) checked 171 exports from 11 articles. Lean reported no dependency on `Classical.choice` for 115 of them, including 15 with empty axiom lists. The HOL4 list and Candle articles are counted separately.

### HOL4 lists

The checked-in [article](experiments/list-export/hol4/listPilot.art) is the output of the HOL4 proof logger at [`aee6a90d9856`](https://github.com/HOL-Theorem-Prover/HOL/tree/aee6a90d9856a842f4cbd2bfc44efb7067a141e4). It has 32,631 bytes with SHA-256 `1681f6e68aad9bca213829f57601aeb2f28015edda46d7bee92026f438338c75`. OpenTheory 1.4 (20230321) exports these three sequents. The reader processes 7,067 tokens with maximum stack depth 44 and ends with an empty stack and 1,085 dictionary entries.

| Public declaration | Proof / export line | Distinct / new steps | Source imports | Signature, audit, consumer |
| --- | ---: | ---: | --- | --- |
| `Hol2Lean.APPEND_NIL` | 6826 / 7061 | 355 / 355 | 1–8, 10 | pass |
| `Hol2Lean.APPEND_ASSOC` | 5568 / 7067 | 402 / 133 | 1–8, 10 | pass |
| `Hol2Lean.REVERSE_APPEND` | 7049 / 7055 | 651 / 163 | 1–10 | pass |

The two append proofs share 269 steps. They require 488 declarations in total. The reversal proof uses all of those plus 163 more. The source orientation of associativity is `xs ++ (ys ++ zs) = (xs ++ ys) ++ zs`. The [audit](Tests/Audit.lean) counts the actual replay steps in each Lean proof and rejects any library theorem under `List` in the proof closure.

To trace a result, take its proof line in the [inventory](experiments/list-export/check/inventory.json) and look up that line in `edges`. Each row contains the line, command and operand lines in proof order. The corresponding declaration in `.replay/Generated.lean` is named `n` followed by the line number. For example, `n85` uses `n80` and `n77`. The `tree` count adds one plus the counts of all operands at each step. For reversal the result is 158,117,522. The implementation never constructs this tree.

### Axiom dependencies

The three exports and the [consumer](Tests/Consumer.lean) each depend transitively on exactly `propext` and `Quot.sound`. The audit rejects any other axiom. The consumer reaches all 651 replay steps.

At commit `1ac6b3f`, instance synthesis for `Nonempty (α → β)` introduced `Classical.choice`. The [instance scoped to replay](Hol2Lean/Semantics.lean) now eliminates `Nonempty β` inside the proof of `Nonempty (α → β)`. Given `y : β`, the constant function `fun _ => y` suffices. The public signatures and proof graph are unchanged.

The machine theorem `Hol2Lean.execute_sound` and `Rule.check` now pass the same two-axiom policy. The checker uses decidable equality on source names and dictionary keys, scans namespace separators as ASCII bytes, and starts the dictionary with a fixed power-of-two bucket count. These choices avoid classical proof dependencies in general-purpose library instances. The [renderer](Hol2Lean/Render.lean) handles disappearing free variables by eliminating `Nonempty` into the proposition being proved. The axiom audit alone does not establish derivability in intuitionistic Zermelo–Fraenkel set theory (IZF).

[Import 3](Hol2Lean/Standard.lean) now uses the 13-step OpenTheory extensionality replay. At lines 123 and 234 that article imports the universal quantifier and truth equations checked in `bool-def`. Its third assumption, at line 350, is the raw extensionality principle with the Boolean definitions expanded. [Imports.eta](Hol2Lean/Imports.lean) proves this exact principle in Lean. The links appear in the proof closures of all three list results. The 651-step count covers the HOL4 article itself.

### Why the reverse proof is independent

The first article export is reversal. [Replay](Hol2Lean/Replay.lean) identifies all three exports by their full sequents and schedules the two append roots first. [Import 9](Hol2Lean/Imports.lean) proves by list induction that for each input `xs` some fixed `r` satisfies `xs.reverseAux ys = r ++ ys` for every accumulator `ys`. The induction step uses the replayed associativity theorem. Setting `ys` to `[]` and using the replayed right identity identifies `r` with `xs.reverse`. This yields the reverse equations without calling `List.reverse_cons`, `List.reverseAux_eq_append` or `List.append_assoc`. The audit checks that both replayed laws and the accumulator proof are present in reversal.

### Rejection tests

- The reader rejects qualified term variables such as `N.x` and accepts a literal escaped dot in `N\.x`. Both `axiom` and `thm` reject repeated hypotheses, including ones that differ only by renaming bound variables. Inference rules can still merge shared hypotheses.
- [Reader tests](Tests/Reader.lean) exercise malformed literals and commands, dictionary misses, wrong operands, a corrupted inference, a renamed target used as an assumption, abstraction over a variable free in a hypothesis, and a dropped hypothesis. They check the diagnostic. The positive controls cover capture during type and term substitution, a handwritten reflexivity proof and an exported hypothesis that becomes an explicit Lean argument.
- [Package checks](Tests/Coverage.lean) reject open definitions, hidden type parameters, mismatched type instances, redefinitions and unresolved imports. The driver also pairs the right identity sequent with the associativity declaration and requires a kernel type mismatch.
- [Withholding import 9](Tests/WithoutReverse.lean) builds both append proofs, checks their signatures and verifies the absence of the reverse assumption, proof root and export.
- [The driver](scripts/check.py) builds three temporary public modules. Each omits one declaration. The unchanged rewrites in the [consumer](Tests/Consumer.lean) must fail with an unknown identifier naming that declaration.
- The full run replaces line 85 with `thm` and requires the reference checker to report stack underflow. It regenerates [the shortcut article](Tests/shortcut.art) from the three exports and requires the reference checker to find three assumptions identical to exports. OpenTheory emits this file with an implicit version. The Lean test adds an explicit v6 header and renames the list binders.

## What the proof guarantees

[The model](Hol2Lean/Model.lean) evaluates terms under a valuation and a separate environment for bound indices. Each type domain is nonempty. The model specifies the meaning of equality, extensional booleans and functions, application of a lambda, changes to one free variable, and how type and term substitutions act on atoms and domains. The proofs show how closing, opening and substitution interact with evaluation under binders. A valid sequent holds at every valuation satisfying **all** its hypotheses.

The [rule checker](Hol2Lean/Kernel.lean) constructs a `Fact.valid` proof at each inference. A fact carries its own source obligations. The [machine](Hol2Lean/Article.lean) checks that every exported obligation occurs among the recorded `axiom` commands. Its theorem `Hol2Lean.execute_sound` says that for any decoded program that executes successfully, every export is valid in every such model that satisfies the article's assumptions. This statement does not require the reader to recognize a particular list article.

There are three separate boundaries to keep in mind.

1. **Bytes to commands.** The [checked decoder](Hol2Lean/Decoder.lean) retains proofs of the UTF-8 round trip, explicit v6 header, exact line numbering after removing comments and blank lines, canonical token spellings, and successful execution. `CheckedArticle.sound` transfers machine validity to such a record. The lexical checks specify a supported subset. Agreement with the entire external OpenTheory implementation remains unproved. The conformance predicate compares the lines as UTF-8 bytes. `CheckedArticle.sound` passes the same two-axiom audit as the decoded machine. This audit covers the theorem and its statement, without asserting that all code used to read a file has this footprint.
2. **Commands to sequents.** A defined constant carries its instantiated body. The model evaluates that body, so its equation follows by reflexivity. Freshness, closedness, consistency of repeated type parameters and absence of hidden type parameters are checked. `defineConstList` substitutes closed bodies and discharges only the corresponding equations. [Library.link](Hol2Lean/Package.lean) transports proofs across hypothesis permutations and replaces intermediate imports with their transitive source obligations. Conservative type definitions remain unsupported.
3. **Sequents to Lean.** [Bridge.correct](Hol2Lean/Bridge.lean) proves evaluation commutes with erasing an intrinsically typed term, given a realization of the primitive operations at a model world. It covers binders, free variables, application and transparent definitions. The sequent lemma handles all hypotheses. For closed exports, the [certificate generator](Hol2Lean/Certify.lean) quotes the source tree separately and reads the actual kernel declaration type. The kernel checks that one typed term erases to that tree and denotes that type. Certificates use arbitrary small Lean types for the type parameters. The public proofs retain independent universes. This result is conditional on the realization laws and does not construct an entire model. The metaprogram that selects and quotes a source tree remains a boundary.

## Standard library coverage

[Per-export axiom and reuse table](experiments/opentheory/exports.csv) · [Input files and report fields](experiments/opentheory/)

The [manifest](experiments/opentheory/articles.json) pins article hashes from [OpenTheory 1.4](https://github.com/gilith/opentheory/tree/4e7d25943446ff209fb627167b93567bd8c38118/data/theories). The standard and extended runs check all 13,606 local inference declarations and all 171 exports. They also check correspondence certificates for the closed exports. Each export count below matches the raw `thm` count and reference output. Reuse counts local proof nodes already reached by earlier exports in the same article, counted once per later export. The final two columns count exports.

| Article | Exports | Steps | Reuse | Uses Lean choice | No axioms |
| --- | ---: | ---: | ---: | ---: | ---: |
| bool-def | 10 | 10 | 0 | 1 | 9 |
| axiom-extensionality | 1 | 13 | 0 | 0 | 0 |
| axiom-choice | 1 | 45 | 0 | 1 | 0 |
| bool-int | 82 | 4,719 | 16,713 | 0 | 0 |
| bool-ext | 2 | 267 | 179 | 0 | 0 |
| bool-class | 41 | 3,498 | 30,187 | 41 | 0 |
| function-def | 8 | 42 | 16 | 0 | 6 |
| function-thm | 18 | 1,874 | 3,501 | 5 | 0 |
| natural-thm | 2 | 2,388 | 208 | 2 | 0 |
| list-append-def | 4 | 393 | 687 | 4 | 0 |
| natural-add-def | 2 | 357 | 353 | 2 | 0 |

The [audit](Hol2Lean/Audit.lean) distinguishes source obligations, use of the `select` symbol, and the dependencies Lean actually reports for the statement and proof. Of the 56 exports depending on Lean choice, 55 use the HOL choice principle through their recorded derivations. The remaining export is the conditional equation at `bool-def` line 789. It defines a function with `select`, interpreted by `Classical.epsilon`. Its definition proof uses reflexivity and needs no source axiom. These counts describe the checked derivations. Another proof of the same statement may use different axioms.

The [data imports](Hol2Lean/Data.lean) prove induction, successor injectivity, and successor nonzeroness for Lean `Nat`, and list recursion for Lean `List`. This lets the importer check selected downstream articles without reconstructing the two HOL type definitions. The [list](Tests/Lists.lean) and [addition](Tests/Addition.lean) consumers derive agreement with Lean append and addition from the replayed recursion equations. Both consumers inherit the choice dependency of the standard articles. The separate HOL4 list proof uses neither consumer.

The [survey](Tests/Survey.lean) tests five more articles. `axiom-infinity` uses the external type `ind`. Both `natural-def` and `list-def` need `defineTypeOp`. The first unresolved symbols in `list-append-thm` and `natural-add-thm` are `Set.set` and `Number.Natural.<=`, respectively. No exports from those five are counted. The next foundational task is to interpret `ind` and support conservative type definitions. A separate HOL4 export for [Candle](experiments/candle/) is described below.

### Library measurements

The following elapsed times and peak resident sizes are per Leap child in one `python3 scripts/check.py --library` run. Each stage built the listed proof modules with earlier modules cached. Runtime includes loading and re-reading prerequisites. The initial offline build also checked HOL4, independent signatures, correspondence and negative controls.

| Stage | Seconds | Peak MiB |
| --- | ---: | ---: |
| Offline fixtures and tests | 17.03 | 425.8 |
| Boolean logic, including choice | 37.08 | 844.7 |
| Functions | 34.19 | 702.5 |
| Natural numbers | 24.01 | 627.6 |
| List definitions | 6.62 | 496.5 |
| Addition | 6.97 | 472.3 |

## Statement translation

Before the CakeML store pilot, the [independent check](README.md#check-with-standard-lean) built all 257 jobs with standard Lean 4.36.0 in a fresh directory. The build and report took 595 seconds with `--threads 1`. A separate offline Leap build of the same targets started with only Git-tracked files and reused 128 modules from the user cache. Both builds checked the [session consumer](Tests/CandleSession.lean) and the [HOL semantics tests](Tests/CandleSemantics.lean).

The [coverage reports](Tests/StatementCoverage.lean) matched byte for byte. Across seven models they record 959 symbol mappings, 1,004 proofs, 30 exclusions and no open statements. Counts are per model, so a fact proved for both the handwritten and generated syntax counts twice. Every proof record lists `propext`, `Quot.sound` and `Classical.choice`. The kernel contracts cover all 13 inferences and all six theory updates.

Both builds use the same [HOL4 exports and interpretations](experiments/statements/). This checks that the two toolchains accept the same proofs and report the same dependencies. The HOL4 exporter and the choice of interpretations remain part of the trust boundary.

The [CakeML store pilot](experiments/statements/#cakeml-store-extension) added an eighth model in Leap. All seven earlier reports stayed unchanged. Leap certified eight more facts, including `store_type_extension_weakS` with zero changes to the 14 mappings frozen after reflexivity and transitivity. The earlier standard Lean run did not cover this model, but the [later one](#cakeml-typing-and-stores) does.

### CakeML typing and stores

The [reference model](experiments/statements/#reference-expressions) has 379 facts about expressions. Function calls, recursion and polymorphism added 16 of them, constructors, conditionals and `raise` another 23, patterns, handlers and annotations 44, `open`, shape assertions and the full expression typing theorems 38, the collection, string, byte-array and equality operators 41, and arithmetic, comparisons, conversions, bit operations and foreign calls the last 156. A second table adds 110 facts: 73 about [declarations, whole programs and the initial state](experiments/statements/#declarations-and-whole-programs) and 37 about the [operators without a type](experiments/statements/#operators-without-a-type).

The 207-module Leap build passed with warnings treated as errors. The 14 earlier model reports and the Candle operation counts matched the saved baseline. The [independent check](README.md#check-with-standard-lean) then built all 415 jobs from scratch with standard Lean 4.36.0. The build and report took 809 seconds with `--threads 1`, and the coverage report matched Leap's byte for byte.

| Coverage in Leap | Models | Mappings | Proved | Excluded | Open |
| --- | ---: | ---: | ---: | ---: | ---: |
| Reference expressions | 1 | 534 | 379 | 0 | 0 |
| Declarations, programs and the remaining operators | 1 | 452 | 110 | 0 | 0 |
| CakeML including the pilot | 8 | 1,352 | 671 | 0 | 0 |
| Whole statement suite | 15 | 2,311 | 1,675 | 30 | 0 |

Counts cover the selected articles. The 85 CakeML articles come from the pinned HOL4 and CakeML sources. The export reported zero unexpected oracle tags, and a second export reproduced all 255 files byte for byte. The only Lean axioms reported for these certificates are `propext`, `Quot.sound` and `Classical.choice`. The [sequence theorem](Hol2Lean/CakeML/Trace.lean), [store tests](Tests/CakeML.lean), [expression tests](Tests/CakeMLReferences.lean) and [program tests](Tests/CakeMLDeclarations.lean) are separate from these counts.

Assignment and allocation quantify over both static typing judgments. The earlier canonical-values table supplies function typing and leaves expression typing as a parameter. The reference table now supplies both judgments and [proves both binder weakening laws](Hol2Lean/CakeML/Expansion.lean). Its audit compares shared symbols with the two earlier tables at one fixed instance each. A changed expression or function typing judgment is rejected.

The [reference evaluator](Hol2Lean/CakeML/Evaluation.lean) returned 7 after a write and read, and 1 in the program that distinguishes argument order. Lean also checked both exact results and applied the exported expression soundness contract to them. The [tests](Tests/CakeMLReferences.lean) also run captured variables, mutual recursion at two clock budgets, a diverging loop that times out, short-circuit connectives, exceptions raised after an allocation, or-patterns, guards with side effects, handlers, module opening with local variable shadowing, shape assertions on primitives, constructors, tuples and lists, bounds errors for every kind of collection, pointer equality under an oracle whose answers vary, both roundings of integer division, bit operations on negative integers, both string orders, and foreign calls that answer, answer with the wrong length or stop the program.

Lean proves HOL4's original `exp_type_sound`, `op_type_sound`, `shape_type_sound`, `decs_type_sound` and `semantics_type_sound`. The last one says that a well-typed program never has the behaviour `Fail`, which stands for a type error at run time. It assumes an invariant on the starting state, and `prim_type_sound_invariants` proves this invariant for CakeML's initial state. Every constructor and field of the types in these statements has a certified HOL4 law, including the 15 operators that CakeML cannot type.

The [program tests](Tests/CakeMLDeclarations.lean) apply the last two theorems to a program with a polymorphic datatype, an exception and a module. They also prove that a program which sends the same byte forever has exactly one behaviour. Five test expectations were changed to wrong values in a copy, and Lean rejected each one.

Three limits remain. The 14 floating-point functions stand for unspecified operations of the right type, so nothing about IEEE arithmetic was checked. The theorems start from a typing derivation, so the parser and type inference are outside. Lean cannot run programs that force thunks, compare references or inspect words and floating-point results. The theorems cover them.

## Candle kernel

The [Candle article](experiments/candle/candleRefl.art) exports `holKernelProof.REFL_thm`. Its 89,179 commands yield 8,661 inferences. The [audit](Tests/CandleAudit.lean) checks that the downstream proof reaches every inference and validates the parent edges. It matches all [52 inputs](experiments/candle/dependencies.csv) against the reference checker's sequents. The article imports the definition of `REFL` and the inference rules separately. The reference check rejects overlap of requirements and exports. The Lean reader also rejects an input already relating `REFL` and `THM`.

Six of the input proofs depend on `Classical.choice`, and the dependency reaches 2,069 inferences, including the export. An [independent proof](Hol2Lean/Candle/Direct.lean) of the same statement needs only `propext` and `Quot.sound`. This is a result about the kernel's reflexivity operation. See the [experiment](experiments/candle/) for the interpretation of theory extensions, reproduction steps and limits of this result.

## Historical HOL4 measurements

The full command with `--scale` ran in a fresh copy without project artifacts. OpenTheory and HOL4 were built from source. An unrelated compiler job was running on the same machine. The package check built the reader dependencies before the list build. These are elapsed times and maximum resident sizes reported by `wait4` per child command. They are machine-specific and do not measure simultaneous total system memory.

| Stage | Seconds | Peak MiB |
| --- | ---: | ---: |
| OpenTheory build | 23.47 | 1851.0 |
| HOL4 fetch, build and export | 258.80 | 1154.1 |
| Reference report | 0.47 | 20.4 |
| Both package articles, including reader build | 7.41 | 375.1 |
| Leap build including the separate replay without import 9 | 114.81 | 547.9 |
| Graph and printed derivation | 3.45 | 392.3 |
| Synthetic chain of 10,001 steps | 330.69 | 1000.9 |

[The stress test](Tests/Scale.lean) appends 10,000 symmetry steps to a reflexivity proof. Leap checked all 10,001 named steps, the root type and its axioms (`propext`, `Quot.sound`). An earlier development run took 101.67 seconds and reported 2.13 GiB peak RSS. The longer run occurred under memory and CPU contention. RSS can fall as pages are compressed or swapped out. A 2.9 GiB peak physical footprint was observed for the Leap worker during that run. The chain keeps terms tiny and has no external imports. It establishes a tested graph depth and says little about the cost of large terms or entire libraries. The current reader and generator keep the graph and rendered declarations in memory.

One earlier clean HOL4 build hit a Poly/ML `AdjustSizeAfterMajorGC` assertion while building `src/meson/src`. A fresh retry with the same pins and export script succeeded. If this happens, rerun the full command. The offline checks do not invoke Poly/ML.
