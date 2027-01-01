# OpenTheory articles

The offline inputs are unmodified copies from the [OpenTheory 1.4 checkout](https://github.com/gilith/opentheory/tree/4e7d25943446ff209fb627167b93567bd8c38118/data/theories). The two theory files record the original authorship, versions and provenance. The HOL Light extraction in [bool-def](bool-def.thy) uses the [HOL Light license](HOLLight.txt). [axiom-extensionality](axiom-extensionality.thy) uses the [MIT license](MIT.txt). The HOL Light notice comes from the license URL in the pinned checker's RepositoryConfig.sml.

[articles.json](articles.json) pins the raw article hashes and expected export counts. The first two articles are vendored for offline verification. The library run reads the others from the pinned checkout and checks the raw files and the reference checker's export counts. The survey group records outstanding gaps separately. [Results and trust boundaries](../../RESULTS.md)

From the repository root, run the two articles in dependency order.

```sh
python3 scripts/replay.py experiments/opentheory/bool-def.art experiments/opentheory/axiom-extensionality.art
```

The generated theorem names have the form `Hol2Lean.Replay.pIeL` for zero-based article index I and one-based export line L. Inference names use `n` in place of `e`. Definition numbers follow the order of definition across the input sequence. For example, `p1n123` uses `p0e383`, and `p1n234` uses `p0e347`. Line 350 uses the primitive extensionality proof. The result at `p1e361` supplies import 3 in the HOL4 fixture.

The [per-export CSV](exports.csv) is compared byte for byte with the regenerated table on every library run. In each JSON report, `axioms` lists the transitive Lean dependencies of the declaration, including the type. The `choice` and `axiomFree` fields test membership of `Classical.choice` and emptiness of that list. `mentionsSelect` examines the sequent including expanded definitions. The export's `needs` lists remaining source sequents after linking, each discharged in Lean. In particular `choice` in that list denotes the HOL selection principle. `imports` names the declarations reached by local axiom nodes. The `new` count omits local steps already counted for earlier exports.
