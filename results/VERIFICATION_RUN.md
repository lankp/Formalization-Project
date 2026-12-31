# Verification run

Written by `scripts/verify_all.sh --full`; do not edit by hand.
Procedure: [`VERIFICATION.md`](VERIFICATION.md).

Commit `296582b99676c544990972602a89ffa7855c6f1a`, 2026-12-27T07:40:01Z.

| step | check | result | counts |
|---|---|---|---|
| 1 | build | PASS | lake build: exit 0, 4360 jobs; lake build DerivedCategoriesAndAlgebraicGeometrySpaces: exit 0, 16259 jobs; lake build DerivedCategoriesAndAlgebraicGeometryFull TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples: exit 0, 36303 jobs |
| 2 | errors | PASS | 0 error line(s) in 21 log(s) |
| 2 | gates | PASS | check_gates: 0 new finding(s), 0 count(s) below the baseline, 0 finding(s) in all; runLinter: pass; lint_tiers: pass (5455 + 3543 + 17397 + 680 declarations); lint_style: pass |
| 2 | names | PASS | check_names: self-test passed; check_names: 0 name(s) not declared, 1682 files, 2 tables; check_names: 0 name(s) of Mathlib or AxiomMath declared again, 72858 files of the two |
| 3 | axioms | PASS | audit-Audit: 833 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditExamples: 319 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFull: 1213 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCoherent: 104 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCompleteIntersection: 688 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCounterexamples: 147 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullDerivedEquivalence: 65 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullDirectImage: 158 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullDuality: 111 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullExamples: 94 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullInvariants: 32 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullLocalAlgebra: 650 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullSingularity: 66 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditSpaces: 535 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheck: 11 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckFull: 430 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckSpaces: 11 declarations, 0 outside the three axioms, 0 sorryAx |
| 3 | tests | PASS | LocalCompleteIntersection.lean: compiled |
| 3 | sources | PASS | verify_sources self-test: ok; scan: 0 finding(s) in 1666 Lean files |
| 4 | statements | PASS | default: identical; --spaces: identical; --full: identical |
| 4 | comparator | PASS | lake build preprints DerivedCategoriesAndAlgebraicGeometryComparator: 0 error line(s); lake build preprintsSpaces DerivedCategoriesAndAlgebraicGeometryComparatorSpaces: 0 error line(s); lake build preprintsFull DerivedCategoriesAndAlgebraicGeometryComparatorFull: 0 error line(s); comparator/GL26.json: accepted; comparator/LP26.json: accepted; comparator/Lan26k.json: accepted; comparator/Spaces/GL26.json: accepted; comparator/Spaces/GL26b.json: accepted; comparator/Spaces/LP26.json: accepted; comparator/Spaces/Lan26k.json: accepted; comparator/Spaces/Lan26l.json: accepted |
| 4 | third tier | PASS | check_challenge_terms: no difference; comparator/Full/GL26.json: accepted in pieces, 1 pieces; 267532 constants not checked again, but accepted with all they use in 1 earlier record(s): 267532 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39); comparator/Full/GL26b.json: accepted in pieces, 1 pieces; 267073 constants not checked again, but accepted with all they use in 1 earlier record(s): 267073 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39); comparator/Full/LP26.json: accepted in pieces, 1 pieces; 144593 constants not checked again, but accepted with all they use in 1 earlier record(s): 144593 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39); comparator/Full/Lan26g.json: accepted in pieces, 1 pieces; 261432 constants not checked again, but accepted with all they use in 1 earlier record(s): 261432 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39); comparator/Full/Lan26k.json: accepted in pieces, 1 pieces; 288754 constants not checked again, but accepted with all they use in 1 earlier record(s): 288754 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39); comparator/Full/Lan26l.json: accepted in pieces, 1 pieces; 252494 constants not checked again, but accepted with all they use in 1 earlier record(s): 252494 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39); comparator/Full/Lan26m.json: accepted in pieces, 1 pieces; 161008 constants not checked again, but accepted with all they use in 1 earlier record(s): 161008 in Lan26m.json (solution export df623a7ca5ce727c, commit 578c5a5562d32879f69b9f2a16f8cb3ea4312f47) |
| 4 | pieces | PASS | self-test of `gather` passed |
| 4 | vocabulary | PASS | check_preprints self-test: ok; check_preprints: 0 problem(s) |
| 4 | pages | PASS | check_main_theorems self-test: OK (30 planted defects, 5 correct states); check_main_theorems: 0 problem(s) on 7 page(s); 2 open result(s) need no page |
| 4 | quotes | PASS | check_quotes --self-test: 12/12 cases pass; check_quotes: 1255 quotations compared, 0 difference(s); 134 of sources without TeX here not compared |
| 5 | tags | PASS | tags --self-test: 17/17 cases pass; 1014 tag(s) from DCAG, DerivedCategoriesAndAlgebraicGeometrySpaces, DerivedCategoriesAndAlgebraicGeometryFull; 51 source(s), 588 numbered result(s) in 8 TeX source(s); 0 unknown key, 0 bad label, 0 duplicate, 0 untagged, 0 unlabelled, 134 open |
| 5 | inputs | PASS | inputs: 0 propositions in 1512 modules, 0 proved, 0 open, 0 unaccounted |
| 5 | docs | PASS | check_docs self-test: ok; check_docs: 0 problem(s) in 220 Markdown files |

## Versions

```
commit 296582b99676c544990972602a89ffa7855c6f1a (tracked files modified: 0)
date 2026-12-27T07:40:01Z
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
Stacks path StacksProject
```

## Third tier of the comparator

Written by `scripts/comparator_pieces.py recorded` from the records of the checks in pieces: this run has built
the statements and the solutions of the third tier, and has read the verdicts.  What a verdict in pieces says is in
[`VERIFICATION.md`](VERIFICATION.md), "Comparator".

| preprint | statements | verdict |
|---|---|---|
| [GL26] | 171 | accepted in pieces, 1 pieces; 267532 constants not checked again, but accepted with all they use in 1 earlier record(s): 267532 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [GL26b] | 20 | accepted in pieces, 1 pieces; 267073 constants not checked again, but accepted with all they use in 1 earlier record(s): 267073 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [LP26] | 8 | accepted in pieces, 1 pieces; 144593 constants not checked again, but accepted with all they use in 1 earlier record(s): 144593 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26g] | 50 | accepted in pieces, 1 pieces; 261432 constants not checked again, but accepted with all they use in 1 earlier record(s): 261432 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26k] | 50 | accepted in pieces, 1 pieces; 288754 constants not checked again, but accepted with all they use in 1 earlier record(s): 288754 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26l] | 15 | accepted in pieces, 1 pieces; 252494 constants not checked again, but accepted with all they use in 1 earlier record(s): 252494 in joint.json (solution export 494788c30ed24c9d, commit 4dbcdd399daf51bc3b2301e2c54d23c3397f8f39) |
| [Lan26m] | 63 | accepted in pieces, 1 pieces; 161008 constants not checked again, but accepted with all they use in 1 earlier record(s): 161008 in Lan26m.json (solution export df623a7ca5ce727c, commit 578c5a5562d32879f69b9f2a16f8cb3ea4312f47) |

| record | statements | pieces | constants | kernel | most memory | export of the solution |
|---|---|---|---|---|---|---|
| [GL26] | 171 | 1 | 268 568 | 459 s | 3.2 GB | `1b401e24957749fc` |
| [GL26b] | 20 | 1 | 267 942 | 724 s | 3.2 GB | `926815a449425b1e` |
| [LP26] | 8 | 1 | 144 679 | 80 s | 1.5 GB | `d9b8cbbe9113f6ac` |
| [Lan26g] | 50 | 1 | 262 275 | 529 s | 3.3 GB | `7d8aa4a0eee3110d` |
| [Lan26k] | 50 | 1 | 289 898 | 1063 s | 3.5 GB | `666e2aa6f278fbb6` |
| [Lan26l] | 15 | 1 | 253 480 | 700 s | 3.3 GB | `353366dbd80e983f` |
| [Lan26m] | 63 | 1 | 161 033 | 123 s | 1.5 GB | `683c85c81b739369` |

* constants: the entries of the export of the solution, that is, everything on which the statements and their
  proofs rest; an inductive type with its constructors and recursors is one entry;
* kernel: the time of `leanchecker` by the clock, summed over the accepted pieces;
* most memory: the largest peak of one piece with its swap, in units of 2^30 bytes;
* export: the first 16 digits of the SHA-256 hash of the solution's export, from which the pieces were cut.

## Open inputs and statements

```
## open: 0
## unaccounted: 0
inputs: 0 propositions in 1512 modules, 0 proved, 0 open, 0 unaccounted
```
