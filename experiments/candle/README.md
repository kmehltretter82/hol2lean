# Candle REFL_thm

[The upstream proof](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/monadic/holKernelProofScript.sml#L1945-L1961) concerns the standard Candle kernel. Given a valid term and a matching state, running `REFL` leaves the state unchanged. If it returns a theorem, that theorem is derivable in the input theory. The equality of states covers the oracle as well as the lists of declarations and axioms.

```lean
import Hol2Lean.Candle
import Hol2Lean.Candle.Direct

open Hol2Lean.Candle

#check REFL_thm
#check preservesStandard
#check REFL_thm_choiceFree
```

| Declaration | How the proof works | Lean axioms |
| --- | --- | --- |
| `REFL_thm` | Replays 8,661 HOL4 steps, with Lean proofs for all 52 inputs | `propext`, `Quot.sound`, `Classical.choice` |
| `preservesStandard` | Proves the context extension law for all five updates | `propext`, `Quot.sound` |
| `REFL_thm_choiceFree` | Evaluates the kernel and applies the reflexivity rule | `propext`, `Quot.sound` |
| `REFL_result` | Computes the exact result for every well-typed term in any state | `propext` |

## What Lean proves

The [public result](../../Hol2Lean/Candle.lean) quantifies over the context, input term, initial state, result and final state. The only hypotheses are the source conditions `TERM`, `STATE` and the result of running `REFL`. An [independent signature check](../../Tests/Candle.lean) enforces that type for both proofs.

[Kernel execution](../../Hol2Lean/Candle/Kernel.lean) models types, terms, state, exceptions and sequents, including the failure branches of type inspection. [Typing](../../Hol2Lean/Candle/Typing.lean) proves that a well-typed input produces the success result with the empty hypothesis list and conclusion `t = t`. [The ten rules of derivability](../../Hol2Lean/Candle/Theory.lean) follow [holSyntax](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/syntax/holSyntaxScript.sml#L496-L544).

The generated derivation is parametric in syntax operations and the law [extends_theory_ok](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/candle/standard/syntax/holSyntaxExtraScript.sml#L3566-L3570). The public proof instantiates these operations and supplies a proof of the law.

* [Hypothesis lists](../../Hol2Lean/Candle/Order.lean) use an order that respects binding. [Substitution](../../Hol2Lean/Candle/Substitution.lean) and [renaming](../../Hol2Lean/Candle/Renaming.lean) account for free variables and capture avoidance.
* [Type substitution](../../Hol2Lean/Candle/TypeSubst.lean) preserves constant instances. [Type instantiation](../../Hol2Lean/Candle/Instantiation.lean) retries a binder after a name clash. For valid inputs and replacements, the empty environment always produces a success with the substituted type.
* [Derivation typing](../../Hol2Lean/Candle/Derivation.lean) proves that each hypothesis and conclusion is a well-formed Boolean. This is the part of HOL4's `proves_term_ok` needed here.
* [Theory extensions](../../Hol2Lean/Candle/Extensions.lean) preserve well-formedness under any sequence of new axioms, new constants, constant specifications, new types and type definitions. The [example](../../Tests/CandleContext.lean) exercises all five. Its [consumer](../../Tests/Candle.lean) applies the replay to a term using a specified constant and the abstraction and representation functions of a new type.

The proofs use a Lean interpretation of the HOL4 definitions. They do not prove that the interpretation agrees with every part of the upstream implementation. In particular, Lean checks syntactic derivability here. Semantic soundness of the entire inference system, the Candle executable and the CakeML compiler remain outside this result.

## Check the result

Run the following commands at the repository root. Lean work uses the offline Leap launcher.

```sh
python3 scripts/check.py --candle
python3 scripts/check.py --candle --coverage
```

The first command checks the recorded files offline. The second also builds or reuses the pinned OpenTheory tool and compares its result, requirements and exported statement. It rejects a damaged inference and a purported proof that imports the target itself. The recorded [reference report](reference.txt) has one theorem, 52 distinct requirements, 77 constants and 15 type operators. Its dictionary warning concerns retained references at the end of the article. The operand stack is empty.

The [source statement](../../Hol2Lean/Candle/Source.lean) is transcribed independently. Matching produces evidence that the checked export has exactly that sequent. The [correspondence theorem](../../Hol2Lean/Candle/Correspondence.lean) connects a checked article to the Lean statement for any abstract model satisfying the imports and agreeing on the displayed primitives and variables. The [generated proof](../../Hol2Lean/Candle/Generated.lean) checks each command's proof in Lean. It is independent of the [direct proof](../../Hol2Lean/Candle/Direct.lean).

The [input table](../../Hol2Lean/Candle/Replay.lean) uses the source line to select a proof. Leap checks that proof at the translated type from the article. In the reference checker's numbering, input 48 is the extension law, and inputs 35 and 51 use it to prove the type and equality-construction lemmas. The `preservesTheory` column in the [dependency table](dependencies.csv) marks the three calls using the shared parameter. At the public theorem, `preservesStandard` supplies it. Input 52 is the full conjunction of inference rules. The replay projects its ninth conjunct. Six logical inputs use classical reasoning, including double-negation elimination and Boolean case analysis. Their dependencies reach 2,069 of the 8,661 generated declarations. The CSV lists the axioms of the replay declarations, including their types and the inference soundness wrapper. These counts describe the proof, and the direct proof demonstrates that the statement itself can avoid choice.

The [audit](../../Tests/CandleAudit.lean) checks the imported proof's ancestry from a downstream application and writes every inference's line, parents, rule and Lean axioms to `.replay/candle.json`. It compares each external fact with [the reference requirements](required.art). For the reference checker's headerless sequent sets only, the tests prepend an explicit version 6 header. The proof article itself is the original explicit v6 export.

## Reproduce the export

Run `python3 scripts/check.py --full --candle` for fresh source builds, byte comparisons, reference checks and Lean verification. To regenerate just the Candle article, use the commands below in a new directory. This step requires Git, Python 3, Poly/ML, GNU Make and a C/C++ toolchain. The ordinary offline check needs none of these build tools beyond Python and Leap.

```sh
experiments/candle/export.sh /tmp/hol2lean-candle
cd /tmp/hol2lean-candle/slice/candle/standard/monadic
```

The [exporter](export.sh) pins [CakeML](https://github.com/CakeML/cakeml/tree/b149d738c9e784fde5ade985097bc26ec3ee19e6) and [HOL4](https://github.com/HOL-Theorem-Prover/HOL/tree/b92a6db59ff2b41870fb3481adec0323bdb8803f). CakeML's `holbuild.toml` points at `1c803b0f`, which predates the `HOLFlags` and `int_shift` APIs used in this checkout. We use a separate compatible HOL4 checkout. The Lean toolchain pin and the original source manifests are unchanged.

[Preparation](prepare.py) writes a private HOL project. It checks the source hash, builds the part of `holKernelProofScript.sml` preceding `REFL_thm`, then copies the theorem and proof verbatim into a fresh theory. Thus the original theorem is unavailable as a dependency. HOL4 runs the tactics with its OpenTheory logging kernel. No replacement proof or assumed target is inserted.

The build uses the upstream translator and semantics scripts. To keep memory bounded, it loads [HOL4's `NoTrace` setting](https://github.com/HOL-Theorem-Prover/HOL/blob/b92a6db59ff2b41870fb3481adec0323bdb8803f/src/prekernel/TraceMode.sig) in the separate CakeML dependency heap. HOL4 checks the inferences while discarding intermediate proof trees in those dependencies. Candle's monadic theories use the default heap. The export script requires the OpenTheory kernel in `TraceAndExport` mode and checks that the target has neither an unexpected oracle tag nor any local hypotheses. The exported article records the 52 prerequisite sequents separately from the derivation of `REFL_thm`.

Compare the resulting `candleRefl.art` and `candleRefl.tsv` in the directory above with the files here. [The SML collector](signature.sml) records the polymorphic types of HOL4 constants. [The filter](signature.py) retains the schemes used by the article. The Lean reader checks each instance against its scheme. Only explicitly registered source symbols are accepted.

[CakeML license](CAKEML-LICENSE) · [HOL4 copyright](../list-export/hol4/HOL4-COPYRIGHT)
