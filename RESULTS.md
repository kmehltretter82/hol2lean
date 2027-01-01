# HOL4 list replay

**1 January 2027 · Apple silicon · Leap 4.36-0.20 (`22b9cc423b`, Lean 4.36.0) · Poly/ML 5.9.2**

[Run the checks](README.md#try-it) · [Proof graph and assumptions](experiments/list-export/check/inventory.json) · [Independent OpenTheory report](experiments/list-export/check/listPilot.txt)

## What passed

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

The separate machine theorem `Hol2Lean.execute_sound` still depends on `Classical.choice`. One dependency path runs through the string equality instance used by [type substitution](Hol2Lean/Logic.lean) in Lean 4.36. The [renderer](Hol2Lean/Render.lean) also has a choice fallback for free variables that disappear during inference. The list proofs never use that fallback. The axiom audit alone does not establish derivability in intuitionistic Zermelo–Fraenkel set theory (IZF).

### Why the reverse proof is independent

The first article export is reversal. [Replay](Hol2Lean/Replay.lean) identifies all three exports by their full sequents and schedules the two append roots first. [Import 9](Hol2Lean/Imports.lean) proves by list induction that for each input `xs` some fixed `r` satisfies `xs.reverseAux ys = r ++ ys` for every accumulator `ys`. The induction step uses the replayed associativity theorem. Setting `ys` to `[]` and using the replayed right identity identifies `r` with `xs.reverse`. This yields the reverse equations without calling `List.reverse_cons`, `List.reverseAux_eq_append` or `List.append_assoc`. The audit checks that both replayed laws and the accumulator proof are present in reversal.

### Rejection tests

- The reader rejects qualified term variables such as `N.x` and accepts a literal escaped dot in `N\.x`. Both `axiom` and `thm` reject repeated hypotheses, including ones that differ only by renaming bound variables. Inference rules can still merge shared hypotheses.
- [Reader tests](Tests/Reader.lean) exercise malformed literals and commands, dictionary misses, wrong operands, a corrupted inference, a renamed target used as an assumption, abstraction over a variable free in a hypothesis, and a dropped hypothesis. They check the diagnostic. The positive controls cover capture during type and term substitution, a handwritten reflexivity proof and an exported hypothesis that becomes an explicit Lean argument.
- [Withholding import 9](Tests/WithoutReverse.lean) builds both append proofs, checks their signatures and verifies the absence of the reverse assumption, proof root and export.
- [The driver](scripts/check.py) builds three temporary public modules. Each omits one declaration. The unchanged rewrites in the [consumer](Tests/Consumer.lean) must fail with an unknown identifier naming that declaration.
- The full run replaces line 85 with `thm` and requires the reference checker to report stack underflow. It regenerates [the shortcut article](Tests/shortcut.art) from the three exports and requires the reference checker to find three assumptions identical to exports. OpenTheory emits this file with an implicit version. The Lean test adds an explicit v6 header and renames the list binders.

## What the proof guarantees

[The model](Hol2Lean/Model.lean) evaluates terms under a valuation and a separate environment for bound indices. Each type domain is nonempty. The model specifies the meaning of equality, extensional booleans and functions, application of a lambda, changes to one free variable, and how type and term substitutions act on atoms and domains. The proofs show how closing, opening and substitution interact with evaluation under binders. A valid sequent holds at every valuation satisfying **all** its hypotheses.

The [rule checker](Hol2Lean/Kernel.lean) constructs a `Fact.valid` proof at each inference. A fact carries its own source obligations. The [machine](Hol2Lean/Article.lean) checks that every exported obligation occurs among the recorded `axiom` commands. Its theorem `Hol2Lean.execute_sound` says that for any decoded program that executes successfully, every export is valid in every such model that satisfies the article's assumptions. This statement does not require the reader to recognize a particular list article.

There are three separate boundaries to keep in mind.

1. **Bytes to commands.** The lexer accepts explicit v6 articles in a subset of the [OpenTheory format](https://www.gilith.com/opentheory/article.html). It supports the fixture commands plus `remove`. The decoder, source line numbering and agreement with the external format have tests and an independent checker comparison. There is no proof of conformance from arbitrary serialized bytes.
2. **Commands to sequents.** The theorem concerns the exports and obligations returned by the machine. It proves logical validity under the model laws. It does not prove that the stack machine accepts exactly the same files or records exactly the same provenance as the external checker. New constant and type definitions are outside this fragment.
3. **Sequents to Lean.** The [renderer](Hol2Lean/Render.lean) interprets HOL booleans as `Prop`, equality as Lean equality, quantification as universal quantification, and list operations on ordinary `List α`. Type parameters have separate universes and `[Nonempty α]` instances. Each inference becomes a named proof using [the shallow rule soundness theorem](Hol2Lean/Semantics.lean) or direct specialization of an earlier polymorphic proof. Leap checks each term against the type generated from its sequent. The [public names](Hol2Lean.lean) inherit the types of their proof roots. The generic model theorem and the generated Lean proofs are checked separately. There is no formal proof that the renderer implements a particular instance of the abstract model. [The source transcription](Hol2Lean/Reference.lean), [independent signatures](Tests/Signatures.lean) and dependency checks test that correspondence for this pilot.

## Coverage and next step

The pinned [OpenTheory checkout](https://github.com/gilith/opentheory/tree/4e7d25943446ff209fb627167b93567bd8c38118/data/theories) contains the HOL Light package `axiom-extensionality` 1.9 and its sole dependency `bool-def` 1.11. The [coverage test](Tests/Coverage.lean) checks both raw articles separately to expose the first blocker in each. Source counts are `thm` commands. Reference counts come from the reference tool's exported article.

| Article | Source | Reference | Lean exports | First blocker |
| --- | ---: | ---: | ---: | --- |
| [bool-def](https://github.com/gilith/opentheory/tree/4e7d25943446ff209fb627167b93567bd8c38118/data/theories/bool-def) | 10 | 10 | 0 | Unsupported `defineConst` at line 118. The file also uses `pop`. |
| [axiom-extensionality](https://github.com/gilith/opentheory/tree/4e7d25943446ff209fb627167b93567bd8c38118/data/theories/axiom-extensionality) | 1 | 1 | 0 | Missing interpretation for `Data.Bool.!` at line 81. |

Both articles stop before proof generation. Neither reaches an inference failure or a resource limit. Later assumptions remain untested. The next step is to implement conservative constant definitions, `pop` and the standard Boolean namespace, then retry these same packages. A small Candle lemma would be a useful later export experiment. No Candle or CakeML theorem has been imported.


## Measurements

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
