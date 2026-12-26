# Verification run

Written by `scripts/verify_all.sh --full`, except the section "Third tier of the comparator", which is
written from the records of those runs.
Procedure: [`VERIFICATION.md`](VERIFICATION.md), "Comparator" and "End-to-end run".

Commit `0818fa8eb5135119eb84e97c2b1c203bd09396b9`, 2026-12-25T13:38:16Z.

| step | check | result | counts |
|---|---|---|---|
| 1 | build | PASS | lake build: exit 0, 4353 jobs; lake build FourierMukaiSpaces: exit 0, 16246 jobs; lake build FourierMukaiFull FourierMukaiExamples: exit 0, 36093 jobs |
| 2 | errors | PASS | 0 error line(s) in 19 log(s) |
| 2 | gates | PASS | check_gates: 0 new finding(s), 0 count(s) below the baseline, 910 finding(s) in all; runLinter: pass; lint_tiers: pass (5491 + 3501 + 16362 + 609 declarations); lint_style: pass |
| 2 | names | PASS | check_names: self-test passed; check_names: 0 name(s) not declared, 1626 files, 2 tables |
| 3 | axioms | PASS | audit-Audit: 795 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditExamples: 295 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFull: 1223 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCoherent: 104 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCompleteIntersection: 691 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullCounterexamples: 147 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullDerivedEquivalence: 65 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullDuality: 112 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullExamples: 94 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullInvariants: 32 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullLocalAlgebra: 651 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullSingularity: 66 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditSpaces: 523 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheck: 11 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckFull: 430 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckSpaces: 11 declarations, 0 outside the three axioms, 0 sorryAx |
| 3 | sources | PASS | verify_sources self-test: ok; scan: 0 finding(s) in 1611 Lean files |
| 4 | statements | PASS | default: identical; --spaces: identical; --full: identical |
| 4 | comparator | PASS | lake build Preprints FourierMukaiComparator: 0 error line(s); lake build PreprintsSpaces FourierMukaiComparatorSpaces: 0 error line(s); comparator/GL26.json: accepted; comparator/LP26.json: accepted; comparator/Lan26k.json: accepted; comparator/Spaces/GL26.json: accepted; comparator/Spaces/GL26b.json: accepted; comparator/Spaces/LP26.json: accepted; comparator/Spaces/Lan26k.json: accepted; comparator/Spaces/Lan26l.json: accepted |
| 4 | vocabulary | PASS | check_preprints self-test: ok; check_preprints: 0 problem(s) |
| 4 | pages | PASS | check_main_theorems self-test: OK (23 planted defects); check_main_theorems: 0 problem(s) on 6 page(s) |
| 4 | quotes | PASS | check_quotes --self-test: 12/12 cases pass; check_quotes: 1124 quotations compared, 0 difference(s); 134 of sources without TeX here not compared |
| 5 | tags | PASS | tags --self-test: 17/17 cases pass; 941 tag(s) from FourierMukai, FourierMukaiSpaces, FourierMukaiFull; 48 source(s), 392 numbered result(s) in 7 TeX source(s); 0 unknown key, 0 bad label, 0 duplicate, 0 untagged, 0 unlabelled, 0 open |
| 5 | inputs | PASS | inputs: 0 propositions in 1469 modules, 0 proved, 0 open, 0 unaccounted |
| 5 | docs | PASS | check_docs self-test: ok; check_docs: 0 problem(s) in 168 Markdown files |

The six modified tracked files are the configurations `comparator/Full/*.json`, moved away during this
run: the third tier was checked in runs of its own, below.  The statements and the solutions of the
third tier were built in the same tree, without an error.

## Third tier of the comparator

On the same commit, with the same Lean.  `lake build --no-build` finds the statements and the solutions
of all six preprints up to date at this commit.

| preprint | statements | checked by | constants | kernel | most memory | export of the solution |
|---|---|---|---|---|---|---|
| [GL26] | 171 | 20 pieces: accepted | 268 613 | 12.7 h | 11.5 GB | `b7e0e5566848bba6` |
| [GL26b] | 20 | 13 pieces: accepted | 271 653 | 7.5 h | 12.0 GB | `f0f9a02e94ad5d22` |
| [LP26] | 8 | one run of Lake's comparator: accepted | | 3.1 h, the whole run | 11.2 GB | |
| [Lan26g] | 50 | 24 pieces: accepted | 265 918 | 8.4 h | 11.6 GB | `629ceb1bae529ba8` |
| [Lan26k] | 50 | 29 pieces: accepted | 289 850 | 8.6 h | 11.8 GB | `e68cb0a34064ab80` |
| [Lan26l] | 15 | 15 pieces: accepted | 253 218 | 6.6 h | 11.5 GB | `f16adcd73146c300` |

What a verdict in pieces says, and what it trusts beyond one run of the comparator, is in
[`VERIFICATION.md`](VERIFICATION.md), "Comparator".  For each preprint checked in pieces, Lake's comparator has
accepted the statements and the axioms, and the accepted pieces cover all constants of the export.  The
columns:

* constants: the entries of the solution's export, that is, everything on which the statements and their
  proofs rest; an inductive type with its constructors and recursors is one entry;
* kernel: the time of `leanchecker` by the clock, summed over the pieces; pieces ran side by side in part, up
  to four for [GL26], and then the time includes waiting;
* most memory: the largest peak of one piece with its swap, in units of 1000 MB, a MB being 2^20 bytes; for
  [LP26] the peak of the kernel's process;
* export: the first 16 digits of the SHA-256 hash of the solution's export, from which the pieces were cut.

No piece was rejected.  One interval of [GL26] was stopped when the memory was full, and one of [Lan26k] when it
had reached 20.6 GB, which is no verdict; they were cut into smaller pieces, and these were accepted.  One piece of
[Lan26k], a single theorem of AxiomMath, was checked with the definition
`AlgebraicGeometry.RingedSite.sheafHomComplex` closed; the definition is accepted with its body in another piece.

## Versions

```
commit 0818fa8eb5135119eb84e97c2b1c203bd09396b9 (tracked files modified: 6)
date 2026-12-25T13:38:16Z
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

## Open inputs and statements

```
## open: 0
## unaccounted: 0
inputs: 0 propositions in 1469 modules, 0 proved, 0 open, 0 unaccounted
```
