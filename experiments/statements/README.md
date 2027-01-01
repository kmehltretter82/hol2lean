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
| `Library.lean` | 46 about library constants, including the three axioms of `bool` that matter here |
| `Faithful.lean` | 21 of the 23 stored about the `parmove` definitions |
| `Statement.lean` | `parmove_correct`, from the direct Lean proof |

The two skipped facts, `path_def_primitive` and `pmov_def_primitive`, are HOL4's internal encodings of recursion. The equations and induction principles derived from them are proved. For `MAP`, `LIST_TO_SET`, `UPDATE_LIST`, `I`, numbers, options and pairs, we likewise use the facts HOL4 derives from its internal encodings.

The build fails if a fact has no proof, uses `sorry` or an unexpected axiom, or if the table has a constant without a definition from HOL4. Equality and implication are the exceptions, since HOL4 has no definitions for them.

[The controls](../../Tests/Statements.lean) try three wrong Lean definitions, and Lean proves that HOL4's equation is false for each. They also make the translator emit three wrong texts, which the kernel rejects.

Run `leap build --wfail +Hol2Lean.Parmove.Statement +Tests.Statements`.

## Limits

- Still trusted: HOL4, the export script, the reader from article bytes to terms, `Meaning.lean`, and Lean.
- Certificates cover types in `Type`. The emitted theorems are also stated for larger universes.
- Lean does not prove that every HOL4 theorem holds under a table that satisfies the definitions. That step rests on the soundness of HOL's logic.
- The other exported theories have no Lean definitions yet, and the type reader does not accept operators with three arguments.
