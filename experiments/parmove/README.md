# Import or rewrite? A comparison on parmove_correct

CakeML's [parallel move algorithm](https://github.com/CakeML/cakeml/blob/b149d738c9e784fde5ade985097bc26ec3ee19e6/compiler/backend/reg_alloc/parmoveScript.sml) orders register moves so that none overwrites a value still needed. `parmove_correct` says the ordered moves have the same effect as performing all of them at once. We bring this theorem to Lean twice and compare the cost.

## Rules fixed before either attempt

- **Same statement.** Both routes prove one Lean proposition over one shared file of definitions. The definitions follow the HOL4 source and count towards neither route.
- **Import.** HOL4 reruns the original script with proof logging. Every lemma stated in the script before the target must be replayed, not supplied as an input. Inputs may be definitions from the script, with the induction and case principles HOL4 derives from them, and theorems from HOL4's or CakeML's libraries. Each input needs a Lean proof.
- **Rewrite.** An agent proves the target in Lean. It may read the HOL4 script. It may not use the article or the import's input proofs.
- **Both.** Leap checks the result. No `sorry`, no added axioms and no `native_decide`. Allowed Lean axioms are `propext`, `Quot.sound` and `Classical.choice`.

| Measure | How it is counted |
| --- | --- |
| Handwritten lines | Nonblank, noncomment lines specific to the route |
| Reused lines | Existing importer code, reported separately |
| Failed checks | Leap or HOL4 runs that ended in an error |
| Checking time and memory | One Leap build of the finished route, with its dependencies already built |
| Axioms | As printed by Lean for the final theorem |

The import counts as a win if it needs fewer handwritten lines or if the rewrite fails. Checking time decides only if the lines are within a quarter of each other.

One agent does both, so the second attempt benefits from the first. The order is recorded with the results.

## Result on 1 January 2027

The rewrite was done first and is complete. The import was stopped once the line rule had decided the outcome, so its theorem has not been replayed.

| | Rewrite | Import |
| --- | --- | --- |
| State | [Proved](../../Hol2Lean/Parmove/Direct.lean) | 161 of 220 inputs proved, article not replayed |
| Handwritten lines | 156 | 163 so far, without the other 59 input proofs and the replay driver |
| Failed checks | 3 | 5, and 2 build path errors |
| Checking time | 3.5 s | About half an hour, estimated from 11 to 13 ms of CPU time per step |
| Axioms | `propext`, `Quot.sound`, `Classical.choice` | Not applicable |

The [shared definitions](../../Hol2Lean/Parmove/Defs.lean) take 77 further lines. The HOL4 proofs of the target and its lemmas take 479. The rewrite is shorter partly because it skips HOL4's two intermediate step relations.

HOL4 replays all 30 lemmas and the target in 29 seconds. The article has 11.4 MB, 220,807 inferences and 220 inputs. OpenTheory compresses it to 139,884 inferences. Reading also slows down with length: 100,000 commands took 3.5 seconds and 300,000 took 19. The full compressed article has 1,085,740.

Of the 163 lines, 48 define HOL4 library constants that other list-based imports could reuse. The [input test](../../Tests/ParmoveInputs.lean) records which share of the inputs the tactic proves. `prepare.py` produces the two HOL4 theories for the [Candle exporter's](../candle/export.sh) source tree.
