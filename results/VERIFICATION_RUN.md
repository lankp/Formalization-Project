# Verification run

Written by `scripts/verify_all.sh --full`; do not edit by hand.
Procedure: [`VERIFICATION.md`](VERIFICATION.md), "End-to-end run".

Commit `a2720e4d208636095d5ab354a62713e8baa6bb9d`, 2026-12-23T22:08:58Z.

| step | check | result | counts |
|---|---|---|---|
| 1 | build | PASS | lake build: exit 0, 4236 jobs; lake build FourierMukaiSpaces: exit 0, 16054 jobs; lake build FourierMukaiFull: exit 0, 29768 jobs |
| 2 | errors | PASS | 0 error line(s) in 10 log(s) |
| 2 | gates | PASS | check_gates: 0 new finding(s), 0 count(s) below the baseline, 988 finding(s) in all; runLinter: pass; lint-style: pass |
| 3 | axioms | PASS | audit-Audit: 590 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFull: 1407 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditFullLocalAlgebra: 524 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditSpaces: 502 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheck: 11 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckFull: 533 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckSpaces: 13 declarations, 0 outside the three axioms, 0 sorryAx |
| 3 | sources | PASS | scan: 0 forbidden construct(s) |
| 4 | statements | PASS | default: identical; --spaces: identical; --full: identical |
| 4 | comparator | PASS | lake build Preprints FourierMukaiComparator: 0 error line(s); lake build PreprintsSpaces FourierMukaiComparatorSpaces: 0 error line(s); comparator/GL26.json: accepted; comparator/LP26.json: accepted; comparator/Lan26k.json: accepted; comparator/Spaces/GL26.json: accepted; comparator/Spaces/GL26b.json: accepted; comparator/Spaces/LP26.json: accepted; comparator/Spaces/Lan26k.json: accepted |
| 4 | vocabulary | PASS | check_preprints self-test: ok; check_preprints: 0 problem(s) |
| 5 | tags | PASS | 679 tag(s) from FourierMukai, FourierMukaiSpaces, FourierMukaiFull; 43 source(s), 392 numbered result(s) in 7 TeX source(s); 0 unknown key, 0 bad label, 0 duplicate, 0 untagged, 0 unlabelled, 14 open |
| 5 | inputs | PASS | inputs: 4 propositions, 4 proved, 0 open, 0 unaccounted |
| 5 | docs | PASS | check_docs: 0 problem(s) in 83 Markdown files |

## Versions

```
commit a2720e4d208636095d5ab354a62713e8baa6bb9d (tracked files modified: 0)
date 2026-12-23T22:08:58Z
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
inputs: 4 propositions, 4 proved, 0 open, 0 unaccounted
```
