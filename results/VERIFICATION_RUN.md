# Verification run

Written by `scripts/verify_all.sh --full`; do not edit by hand.
Procedure: [`VERIFICATION.md`](VERIFICATION.md), "End-to-end run".

Commit `ecc0806a64c965892f81332811d42c13c1b78ee3`, 2026-12-09T09:05:55Z.

| step | check | result | counts |
|---|---|---|---|
| 1 | build | PASS | lake build: exit 0, 3989 jobs; lake build FourierMukaiSpaces: exit 0, 16259 jobs; lake build FourierMukaiFull: exit 0, 28595 jobs |
| 2 | errors | PASS | 0 error line(s) in 8 log(s) |
| 2 | gates | PASS | check_gates: 0 new finding(s), 0 count(s) below the baseline, 1041 finding(s) in all; runLinter: pass; lint-style: pass |
| 3 | axioms | PASS | audit-Audit: 250 declarations, 0 outside the three axioms, 0 sorryAx; audit-AuditSpaces: 1500 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheck: 18 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckFull: 668 declarations, 0 outside the three axioms, 0 sorryAx; statement-check-StatementCheckSpaces: 15 declarations, 0 outside the three axioms, 0 sorryAx |
| 3 | sources | PASS | scan: 0 forbidden construct(s) |
| 4 | statements | PASS | default: identical; --spaces: identical; --full: identical |
| 5 | tags | PASS | 406 tag(s) from FourierMukai, FourierMukaiSpaces, FourierMukaiFull; 18 source(s), 344 numbered result(s) in 6 TeX source(s); 0 unknown key, 0 bad label, 0 duplicate, 0 untagged, 0 unlabelled |
| 5 | inputs | PASS | inputs: 189 propositions, 189 proved, 0 open, 0 unaccounted |
| 5 | docs | PASS | check_docs: 0 problem(s) in 31 Markdown files |

## Versions

```
commit ecc0806a64c965892f81332811d42c13c1b78ee3 (tracked files modified: 0)
date 2026-12-09T09:05:55Z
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
inputs: 189 propositions, 189 proved, 0 open, 0 unaccounted
```
