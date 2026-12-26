# Verification run

Every check passed.  `scripts/verify_all.sh --full --pieces` wrote this page, except the row "third tier" and the
section "Third tier of the comparator": these come from the records of the joint run.  How each check works is in
[`VERIFICATION.md`](VERIFICATION.md).

Commit `a97762d940d2de6ed1b03e4bff2567bea8c6a204`, 2026-12-26T17:54:11Z.

| step | check | result | counts |
|---|---|---|---|
| 1 | build | PASS | lake build: exit 0, 4356 jobs; lake build FourierMukaiSpaces: exit 0, 16255 jobs; lake build FourierMukaiFull FourierMukaiExamples: exit 0, 36090 jobs |
| 2 | errors | PASS | 0 error line(s) in 20 log(s) |
| 2 | gates | PASS | check_gates: 0 new finding(s), 0 count(s) below the baseline, 0 finding(s) in all; runLinter: pass; lint_tiers: pass (5419 + 3524 + 17049 + 660 declarations); lint_style: pass |
| 2 | names | PASS | check_names: self-test passed; check_names: 0 name(s) not declared, 1654 files, 2 tables |
| 3 | axioms | PASS | audit-Audit: 816 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditExamples: 319 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFull: 1228 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCoherent: 104 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCompleteIntersection: 690 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCounterexamples: 147 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullDerivedEquivalence: 65 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullDuality: 111 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullExamples: 94 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullInvariants: 32 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullLocalAlgebra: 651 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullSingularity: 66 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditSpaces: 522 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheck: 11 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckFull: 430 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckSpaces: 11 declarations, 0 outside the three axioms, 0 sorryAx |
| 3 | tests | PASS | LocalCompleteIntersection.lean: compiled |
| 3 | sources | PASS | verify_sources self-test: ok; scan: 0 finding(s) in 1639 Lean files |
| 4 | statements | PASS | default: identical; --spaces: identical; --full: identical |
| 4 | comparator | PASS | lake build Preprints FourierMukaiComparator: 0 error line(s); lake build PreprintsSpaces FourierMukaiComparatorSpaces: 0 error line(s); lake build PreprintsFull FourierMukaiComparatorFull: 0 error line(s); comparator/GL26.json: accepted; comparator/LP26.json: accepted; comparator/Lan26k.json: accepted; comparator/Spaces/GL26.json: accepted; comparator/Spaces/GL26b.json: accepted; comparator/Spaces/LP26.json: accepted; comparator/Spaces/Lan26k.json: accepted; comparator/Spaces/Lan26l.json: accepted |
| 4 | third tier | PASS | check_challenge_terms: 314 statements, 0 differ; joint run: 40 pieces, 323980 constants, all accepted; each of the six preprints compared with its own modules alone: accepted |
| 4 | pieces | PASS | self-test of `gather` passed |
| 4 | vocabulary | PASS | check_preprints self-test: ok; check_preprints: 0 problem(s) |
| 4 | pages | PASS | check_main_theorems self-test: OK (23 planted defects); check_main_theorems: 0 problem(s) on 6 page(s) |
| 4 | quotes | PASS | check_quotes --self-test: 12/12 cases pass; check_quotes: 1124 quotations compared, 0 difference(s); 134 of sources without TeX here not compared |
| 5 | tags | PASS | tags --self-test: 17/17 cases pass; 941 tag(s) from FourierMukai, FourierMukaiSpaces, FourierMukaiFull; 50 source(s), 392 numbered result(s) in 7 TeX source(s); 0 unknown key, 0 bad label, 0 duplicate, 0 untagged, 0 unlabelled, 0 open |
| 5 | inputs | PASS | inputs: 0 propositions in 1488 modules, 0 proved, 0 open, 0 unaccounted |
| 5 | docs | PASS | check_docs self-test: ok; check_docs: 0 problem(s) in 219 Markdown files |

## Versions

```
commit a97762d940d2de6ed1b03e4bff2567bea8c6a204 (tracked files modified: 0)
date 2026-12-26T17:54:11Z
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

The third tiers of the six preprints rest mostly on the same constants, so they were checked together, in pieces.
The result: the kernel accepts the proof of each of the 314 statements, with no axiom beyond the three
standard ones.  The run used the same Lean and the same Lean files as the commit above.

| statements | pieces | constants | kernel time | most memory | export |
|---|---|---|---|---|---|
| 314 | 40, all accepted | 323 980 | 11.4 h | 11.2 GB | `494788c30ed24c9d` |

* Constants: everything the statements and their proofs rest on.  An inductive type with its constructors and
  recursors counts once.
* Kernel time: the time of `leanchecker` by the clock, summed over the pieces.  Some ran side by side, so it includes
  waiting.
* Most memory: the largest peak of one piece, with swap, in units of 2^30 bytes.
* Export: the first 16 digits of the SHA-256 hash of the file from which the pieces were cut.

One definition, `AlgebraicGeometry.RingedSite.sheafHomComplex`, stands in one piece with its type only; another piece
accepts it with its body.

**Each preprint alone.**  The constants of each preprint, exported from its own modules, were then compared with
the joint export.  Those that are missing there or differ were checked again from the preprint's own export; those
that differ do so only in the proof.

| preprint | statements | constants compared | missing | different proof | checked again | verdict |
|---|---|---|---|---|---|---|
| [GL26] | 171 | 274 059 | 0 | 1 | 1 | accepted |
| [GL26b] | 20 | 273 438 | 8 | 4 | 12 | accepted |
| [LP26] | 8 | 148 719 | 1 | 3 | 4 | accepted |
| [Lan26g] | 50 | 267 679 | 0 | 2 | 2 | accepted |
| [Lan26k] | 50 | 295 646 | 1 | 3 | 4 | accepted |
| [Lan26l] | 15 | 258 892 | 9 | 5 | 14 | accepted |

What a check in pieces trusts beyond one run of the comparator is in [`VERIFICATION.md`](VERIFICATION.md),
"In pieces".

## Open inputs and statements

```
## open: 0
## unaccounted: 0
inputs: 0 propositions in 1488 modules, 0 proved, 0 open, 0 unaccounted
```
