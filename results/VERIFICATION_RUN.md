# Verification run

Written by `scripts/verify_all.sh --full`; do not edit by hand.
Procedure: [`VERIFICATION.md`](VERIFICATION.md).

Commit `c80c7fd3436bdf8a06dfbf31d71a9f90c22770c8`, 2026-12-31T07:18:04Z.

| step | check | result | counts |
|---|---|---|---|
| 1 | build | PASS | lake build: exit 0, 4543 jobs; lake build DerivedCategoriesAndAlgebraicGeometrySpaces: exit 0, 15475 jobs; lake build DerivedCategoriesAndAlgebraicGeometryFull TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples: exit 0, 24307 jobs |
| 2 | errors | PASS | 0 error line(s) in 26 log(s) |
| 2 | gates | PASS | check_gates: 0 new finding(s), 0 count(s) below the baseline, 0 finding(s) in all; runLinter: pass; lint_tiers: pass (6287 + 3931 + 28857 + 7964 declarations); lint_style: pass |
| 2 | files of AxiomMath | PASS | check_taken: 0 new finding(s), 0 count(s) below the list, 1315 in 12681 files |
| 2 | names | PASS | check_names: self-test passed; check_names: 0 name(s) not declared, 15383 files, 1 tables; check_names: 0 name(s) of Mathlib or AxiomMath declared again, 0 of the library, 21305 files of the two read |
| 3 | axioms | PASS | 9869 declarations in 22 audits and statement checks |
| 3 | tests | PASS | LocalCompleteIntersection.lean: compiled |
| 3 | sources | PASS | verify_sources self-test: ok; scan: 0 finding(s) in 15365 Lean files |
| 4 | statements | PASS | default: identical; --spaces: identical; --full: identical |
| 4 | comparator | PASS | lake build preprints DerivedCategoriesAndAlgebraicGeometryComparator: 0 error line(s); lake build preprintsSpaces DerivedCategoriesAndAlgebraicGeometryComparatorSpaces: 0 error line(s); lake build preprintsFull DerivedCategoriesAndAlgebraicGeometryComparatorFull: 0 error line(s); comparator/GL26.json: accepted; comparator/LP26.json: accepted; comparator/Lan26k.json: accepted; comparator/Lan26m.json: accepted; comparator/Spaces/GL26.json: accepted; comparator/Spaces/GL26b.json: accepted; comparator/Spaces/LP26.json: accepted; comparator/Spaces/Lan26k.json: accepted; comparator/Spaces/Lan26l.json: accepted |
| 4 | third tier | PASS | check_challenge_terms: no difference; accepted in pieces: GL26 GL26b LP26 Lan26g Lan26k Lan26l Lan26m Lan26n |
| 4 | pieces | PASS | self-test of `gather` passed |
| 4 | vocabulary | PASS | check_preprints self-test: ok; check_preprints: 0 problem(s) |
| 4 | quotes | PASS | check_quotes --self-test: 12/12 cases pass; check_quotes: 2384 quotations compared, 0 difference(s); 134 of sources without TeX here not compared |
| 5 | tags | PASS | tags --self-test: 19/19 cases pass; 1651 tag(s) from DerivedCategoriesAndAlgebraicGeometry, DerivedCategoriesAndAlgebraicGeometrySpaces, DerivedCategoriesAndAlgebraicGeometryFull; 65 source(s), 651 numbered result(s) in 9 TeX source(s); 0 unknown key, 0 bad label, 0 duplicate, 0 untagged, 0 unlabelled, 33 open, 0 not loaded |
| 5 | inputs | PASS | inputs: 0 propositions in 2594 modules, 0 proved, 0 open, 0 unaccounted |
| 5 | docs | PASS | check_docs self-test: ok; check_docs: 0 problem(s) in 224 Markdown files |

## Versions

```
commit c80c7fd3436bdf8a06dfbf31d71a9f90c22770c8 (tracked files modified: 0)
date 2026-12-31T07:18:04Z
lean-toolchain leanprover/lean4:v4.35.0
Lean (version 4.35.0, x86_64-unknown-linux-gnu, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)
Lake version 5.0.0-src+eb6cafb (Lean version 4.35.0)
mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679
plausible dfa4f38190d07c37e315953e08b90fe2d95b3c24
LeanSearchClient d6b4c7be5be75ec4917c873ac50c756dc1436372
importGraph a41f0e9a4dea23188ea9cc1c41ac9f8bbafe0b93
proofwidgets df72b022e558978a1c50264cfc4d7fec86fa8e04
aesop 4a174c490d8707121c4a9290800489f105d85e07
Qq dce0ad79c486cb1fb504af04f953c3466b0c6db8
batteries 66e469188fe07963e5cf666c7d4433f45b8131c5
Cli c24fe6078c630e89b489bffe59b3e20ac30d12c8
```

## Third tier of the comparator

Written by `scripts/comparator_pieces.py recorded` from the records of the checks in pieces: this run has built
the statements and the solutions of the third tier, and has read the verdicts.  What a verdict in pieces says is in
[`VERIFICATION.md`](VERIFICATION.md), "Comparator".

| preprint | statements | verdict |
|---|---|---|
| [GL26] | 171 | accepted in pieces, jointly with others and with its own modules, 107 pieces; 182679 constants not checked again, but accepted with all they use in 7 earlier record(s): 12074 in config.json (solution export 82dfe8ed2fd5276b, commit ed5662e7084b017bde8d42b30894efa0681459a7, read from its table 85bfbd3337a50584), 671 in Lan26k.json (solution export e769b14223441c78, commit cc5c793c3ff5f17de8d6623311232e6897646101, read from its table fc467d222a6d0638), 9 in Lan26k.json (solution export b77653194cf1111a, commit 4f9809a31e954cbe86d7cdd944a6fbb35cf561c0, names changed by renaming.tsv b47dcf91781a5539), 33 in Lan26k.json (solution export c635bddf1dcc559a, commit 16254180a6e49b05ada6777af16b40237e317dc2), 4 in Lan26k.json (solution export 721dab330b4013f8, commit 4be49d7efdf44850a169265abffd13511e9a5a83), 23 in Lan26k.json (solution export 666e2aa6f278fbb6, commit 296582b99676c544990972602a89ffa7855c6f1a), 169865 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [GL26b] | 20 | accepted in pieces, jointly with others and with its own modules, 107 pieces; 182679 constants not checked again, but accepted with all they use in 7 earlier record(s): 12074 in config.json (solution export 82dfe8ed2fd5276b, commit ed5662e7084b017bde8d42b30894efa0681459a7, read from its table 85bfbd3337a50584), 671 in Lan26k.json (solution export e769b14223441c78, commit cc5c793c3ff5f17de8d6623311232e6897646101, read from its table fc467d222a6d0638), 9 in Lan26k.json (solution export b77653194cf1111a, commit 4f9809a31e954cbe86d7cdd944a6fbb35cf561c0, names changed by renaming.tsv b47dcf91781a5539), 33 in Lan26k.json (solution export c635bddf1dcc559a, commit 16254180a6e49b05ada6777af16b40237e317dc2), 4 in Lan26k.json (solution export 721dab330b4013f8, commit 4be49d7efdf44850a169265abffd13511e9a5a83), 23 in Lan26k.json (solution export 666e2aa6f278fbb6, commit 296582b99676c544990972602a89ffa7855c6f1a), 169865 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [LP26] | 8 | accepted in pieces, jointly with others and with its own modules, 107 pieces; 182679 constants not checked again, but accepted with all they use in 7 earlier record(s): 12074 in config.json (solution export 82dfe8ed2fd5276b, commit ed5662e7084b017bde8d42b30894efa0681459a7, read from its table 85bfbd3337a50584), 671 in Lan26k.json (solution export e769b14223441c78, commit cc5c793c3ff5f17de8d6623311232e6897646101, read from its table fc467d222a6d0638), 9 in Lan26k.json (solution export b77653194cf1111a, commit 4f9809a31e954cbe86d7cdd944a6fbb35cf561c0, names changed by renaming.tsv b47dcf91781a5539), 33 in Lan26k.json (solution export c635bddf1dcc559a, commit 16254180a6e49b05ada6777af16b40237e317dc2), 4 in Lan26k.json (solution export 721dab330b4013f8, commit 4be49d7efdf44850a169265abffd13511e9a5a83), 23 in Lan26k.json (solution export 666e2aa6f278fbb6, commit 296582b99676c544990972602a89ffa7855c6f1a), 169865 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26g] | 50 | accepted in pieces, jointly with others and with its own modules, 107 pieces; 182679 constants not checked again, but accepted with all they use in 7 earlier record(s): 12074 in config.json (solution export 82dfe8ed2fd5276b, commit ed5662e7084b017bde8d42b30894efa0681459a7, read from its table 85bfbd3337a50584), 671 in Lan26k.json (solution export e769b14223441c78, commit cc5c793c3ff5f17de8d6623311232e6897646101, read from its table fc467d222a6d0638), 9 in Lan26k.json (solution export b77653194cf1111a, commit 4f9809a31e954cbe86d7cdd944a6fbb35cf561c0, names changed by renaming.tsv b47dcf91781a5539), 33 in Lan26k.json (solution export c635bddf1dcc559a, commit 16254180a6e49b05ada6777af16b40237e317dc2), 4 in Lan26k.json (solution export 721dab330b4013f8, commit 4be49d7efdf44850a169265abffd13511e9a5a83), 23 in Lan26k.json (solution export 666e2aa6f278fbb6, commit 296582b99676c544990972602a89ffa7855c6f1a), 169865 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26k] | 50 | accepted in pieces, jointly with others and with its own modules, 107 pieces; 182679 constants not checked again, but accepted with all they use in 7 earlier record(s): 12074 in config.json (solution export 82dfe8ed2fd5276b, commit ed5662e7084b017bde8d42b30894efa0681459a7, read from its table 85bfbd3337a50584), 671 in Lan26k.json (solution export e769b14223441c78, commit cc5c793c3ff5f17de8d6623311232e6897646101, read from its table fc467d222a6d0638), 9 in Lan26k.json (solution export b77653194cf1111a, commit 4f9809a31e954cbe86d7cdd944a6fbb35cf561c0, names changed by renaming.tsv b47dcf91781a5539), 33 in Lan26k.json (solution export c635bddf1dcc559a, commit 16254180a6e49b05ada6777af16b40237e317dc2), 4 in Lan26k.json (solution export 721dab330b4013f8, commit 4be49d7efdf44850a169265abffd13511e9a5a83), 23 in Lan26k.json (solution export 666e2aa6f278fbb6, commit 296582b99676c544990972602a89ffa7855c6f1a), 169865 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26l] | 15 | accepted in pieces, jointly with others and with its own modules, 107 pieces; 182679 constants not checked again, but accepted with all they use in 7 earlier record(s): 12074 in config.json (solution export 82dfe8ed2fd5276b, commit ed5662e7084b017bde8d42b30894efa0681459a7, read from its table 85bfbd3337a50584), 671 in Lan26k.json (solution export e769b14223441c78, commit cc5c793c3ff5f17de8d6623311232e6897646101, read from its table fc467d222a6d0638), 9 in Lan26k.json (solution export b77653194cf1111a, commit 4f9809a31e954cbe86d7cdd944a6fbb35cf561c0, names changed by renaming.tsv b47dcf91781a5539), 33 in Lan26k.json (solution export c635bddf1dcc559a, commit 16254180a6e49b05ada6777af16b40237e317dc2), 4 in Lan26k.json (solution export 721dab330b4013f8, commit 4be49d7efdf44850a169265abffd13511e9a5a83), 23 in Lan26k.json (solution export 666e2aa6f278fbb6, commit 296582b99676c544990972602a89ffa7855c6f1a), 169865 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26m] | 425 | accepted in pieces, jointly with others and with its own modules, 107 pieces; 182679 constants not checked again, but accepted with all they use in 7 earlier record(s): 12074 in config.json (solution export 82dfe8ed2fd5276b, commit ed5662e7084b017bde8d42b30894efa0681459a7, read from its table 85bfbd3337a50584), 671 in Lan26k.json (solution export e769b14223441c78, commit cc5c793c3ff5f17de8d6623311232e6897646101, read from its table fc467d222a6d0638), 9 in Lan26k.json (solution export b77653194cf1111a, commit 4f9809a31e954cbe86d7cdd944a6fbb35cf561c0, names changed by renaming.tsv b47dcf91781a5539), 33 in Lan26k.json (solution export c635bddf1dcc559a, commit 16254180a6e49b05ada6777af16b40237e317dc2), 4 in Lan26k.json (solution export 721dab330b4013f8, commit 4be49d7efdf44850a169265abffd13511e9a5a83), 23 in Lan26k.json (solution export 666e2aa6f278fbb6, commit 296582b99676c544990972602a89ffa7855c6f1a), 169865 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26n] | 130 | accepted in pieces, jointly with others and with its own modules, 107 pieces; 182679 constants not checked again, but accepted with all they use in 7 earlier record(s): 12074 in config.json (solution export 82dfe8ed2fd5276b, commit ed5662e7084b017bde8d42b30894efa0681459a7, read from its table 85bfbd3337a50584), 671 in Lan26k.json (solution export e769b14223441c78, commit cc5c793c3ff5f17de8d6623311232e6897646101, read from its table fc467d222a6d0638), 9 in Lan26k.json (solution export b77653194cf1111a, commit 4f9809a31e954cbe86d7cdd944a6fbb35cf561c0, names changed by renaming.tsv b47dcf91781a5539), 33 in Lan26k.json (solution export c635bddf1dcc559a, commit 16254180a6e49b05ada6777af16b40237e317dc2), 4 in Lan26k.json (solution export 721dab330b4013f8, commit 4be49d7efdf44850a169265abffd13511e9a5a83), 23 in Lan26k.json (solution export 666e2aa6f278fbb6, commit 296582b99676c544990972602a89ffa7855c6f1a), 169865 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |

| record | statements | pieces | constants | kernel | most memory | export of the solution |
|---|---|---|---|---|---|---|
| [GL26], [GL26b], [LP26], [Lan26g], [Lan26k], [Lan26l], [Lan26m], [Lan26n], jointly | 869 | 107 | 334 632 | 11.2 h | 10.6 GB | `9e1c80e480d62343` |

* constants: the entries of the export of the solution, that is, everything on which the statements and their
  proofs rest; an inductive type with its constructors and recursors is one entry;
* kernel: the time of `leanchecker` by the clock, summed over the accepted pieces;
* most memory: the largest peak of one piece with its swap, in units of 2^30 bytes;
* export: the first 16 digits of the SHA-256 hash of the solution's export, from which the pieces were cut.

Each preprint of the joint record was then compared, with its own modules alone, with the joint export; what
differs or is missing there was checked again from its own export:

| preprint | compared | checked again |
|---|---|---|
| [GL26] | 261731 names, 0 not in the joint export, 0 with another entry there, of which 0 differ in more than a proof | nothing |
| [GL26b] | 255039 names, 0 not in the joint export, 0 with another entry there, of which 0 differ in more than a proof | nothing |
| [LP26] | 142600 names, 0 not in the joint export, 0 with another entry there, of which 0 differ in more than a proof | nothing |
| [Lan26g] | 250399 names, 0 not in the joint export, 0 with another entry there, of which 0 differ in more than a proof | nothing |
| [Lan26k] | 277984 names, 0 not in the joint export, 0 with another entry there, of which 0 differ in more than a proof | nothing |
| [Lan26l] | 244182 names, 0 not in the joint export, 0 with another entry there, of which 0 differ in more than a proof | nothing |
| [Lan26m] | 239429 names, 0 not in the joint export, 0 with another entry there, of which 0 differ in more than a proof | nothing |
| [Lan26n] | 285349 names, 0 not in the joint export, 0 with another entry there, of which 0 differ in more than a proof | nothing |

* [GL26], [GL26b], [LP26], [Lan26g], [Lan26k], [Lan26l], [Lan26m], [Lan26n], jointly: checked with a definition closed, which another piece accepts with its body: `AlgebraicGeometry.RingedSite.sheafHomComplex`, `CategoryTheory.Limits.getColimitCocone`, `CategoryTheory.Limits.getLimitCone`, `CategoryTheory.inv`, `HomologicalComplexUpToQuasiIso.Qh`, `OreLocalization.instAdd`, `RingedSpaceModuleAdjunction.ClosedQuotientMorphismOfRingedSpaces.pushforwardInternalHomIso`, `Shrink`, `equivShrink`
