# What hol2dk teaches us about reusing a library

Keep the direct HOL4 to Lean translation for Candle. [hol2dk](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/README.md#examples) records HOL Light proofs and has produced Rocq libraries that use native Rocq types. Its most applicable idea here is how it checks the meanings of those types and operations. This is a source review of revision `8d27e12`. We did not run its exporters.

## Check the mapping separately

The [mapping file](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/test/mappings_N.lp#L211-L231) associates HOL Light's `MAP` with Rocq's `List.map`. The [implementation](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/test/mappings_N.v#L2202-L2218) proves the defining property for that choice. A [separate check](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/test/Check_mappings_N.v) requires the resulting module to implement a [signature](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/test/Sig_mappings_N.v). A reviewer can inspect the proof obligation independently of the name substitution.

The same file leaves `FILTER` disabled. HOL Light supplies a proposition-valued predicate. Rocq's filter expects a Boolean test. The [implementation notes](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/test/mappings_N.v#L2322-L2329) explain that the mismatch can surface in later proofs. In hol2lean, [`Lib.filter`](../../Hol2Lean/Lib.lean) accepts a proposition, uses `decide` inside the wrapper and proves HOL4's `list_FILTER` equations. The general wrapper uses classical decidability.

For Candle the [library proofs](../../Hol2Lean/Candle/Monadic/Library.lean) and [shared alignment check](../../Hol2Lean/Alignment.lean) answer two separate questions.

1. Which exported equations or properties hold for the chosen Lean implementation?
2. Is the operation used in the kernel definitionally equal to the one those proofs checked, including all type arguments and nonemptiness instances?

The [negative test](../../Tests/CandleMonadic.lean) substitutes non-strict comparison for strict comparison. The type agrees, yet the equality proof fails. A successful equality check still only transfers the properties proved in step 1. For example, the identity function preserves permutations but leaves the list `[1, 0]` unsorted in ascending order. The [kernel mapping](../../Hol2Lean/Candle/Monadic/Alignment.lean) therefore requires both permutation and sortedness. Withholding either proof fails the audit. Even together, these laws do not determine how a sort orders distinct elements that compare equal.

## Count proofs separately from statements

The [unreleased Lean target](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/CHANGES.md#L6-L13) uses Lambdapi. Its [Makefile](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/Makefile#L484-L562) merges specifications and changes theorem declarations in that shared file into axioms. Proofs live separately. Following dependencies to the proofs matters when assessing a build of a consumer.

In hol2lean, `.source` records the HOL4 term, `.means` certifies its translation, and `.holds` requires a proof. [Statements.proveAll](../../Hol2Lean/Statements.lean) audits the axioms of each `.holds`. The [kernel tests](../../Tests/CandleMonadic.lean) also check the direct `REFL` results independently of that machinery.

## When replay becomes expensive

For articles with proof bodies, try [simplifying inference chains and pruning unused steps](https://github.com/Deducteam/hol2dk/blob/8d27e124bed0c9a4266315c76093d2ca25fa2c87/README.md#L158-L175) before splitting files. Measure the effect on the existing [Candle replay](../candle/) and recheck the final sequent and dependencies. The statement articles here contain no proof graph to prune.
