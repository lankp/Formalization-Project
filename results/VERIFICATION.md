# Verification

What is checked before a result counts as proved, and where each check runs.  The seven steps
are those of `AGENTS.md`, "Verification Before Anything Is Called Proved"; this file says how
they are run.

## Libraries

| root | contents | build | runs in |
|---|---|---|---|
| `FourierMukai` (default) | the modules on Mathlib alone | `lake build`, minutes with Mathlib's cache | every session, CI |
| `FourierMukaiSpaces` | the modules on AxiomMath's algebraic spaces (`scripts/axiommath/spaces-imports.txt`); an AxiomMath theorem beyond these is a hypothesis `…Input` in a file `…Inputs.lean` | ~6 700 AxiomMath modules, more than an hour the first time | every session with the build |
| `FourierMukaiFull` | the whole library: the `…Discharge.lean` modules prove each `…Input` from AxiomMath | ~19 000 AxiomMath modules, ~17 h, 16 GB + 16 GB swap | sessions that keep the full build |

Wave A merges the last two tiers.  Lean and Mathlib are AxiomMath's (`StacksProject/`, commit
`f56a316` of `upstream`); `lakefile.toml` sets `autoImplicit = false`,
`relaxedAutoImplicit = false` and `maxSynthPendingDepth = 3`.

## Pinned statements

`scripts/check_statements.sh` (`--spaces`, `--full`) re-elaborates the `#check`s and
`#print axioms` of `FourierMukaiTest/StatementCheck*.lean` and compares them with
`results/statement-baseline*.txt`, so a weakened statement or a new axiom fails even when every
proof compiles.  `results/PROGRESS.md` lists the pins.

## Comparator

`Preprints/<KEY>.lean` states the numbered results of a preprint with `sorry`;
`FourierMukaiTest/Comparator/<KEY>.lean` proves each by one application of its tagged theorem;
`comparator/<KEY>.json` configures Lake's comparator (it needs `bubblewrap`), which checks that
each statement is proved with the three standard axioms only.  A statement whose proof needs
AxiomMath is in the files of its tier, `Spaces/` (and `Full/`), in all three folders.  The
Mathlib tier's libraries are `Preprints` and `FourierMukaiComparator`, listed module by module in
`lakefile.toml`; the second tier's are `PreprintsSpaces` and `FourierMukaiComparatorSpaces`;
the third tier's are `PreprintsFull` and `FourierMukaiComparatorFull`.

```bash
lake build Preprints FourierMukaiComparator
lake comparator --config comparator/LP26.json
lake build PreprintsSpaces FourierMukaiComparatorSpaces
lake comparator --config comparator/Spaces/LP26.json
lake build PreprintsFull FourierMukaiComparatorFull
lake comparator --config comparator/Full/Lan26l.json
```

`scripts/check_preprints.py` checks that `Preprints/` imports only Mathlib, AxiomMath and
`Defs.lean` files (which hold no theorem), that `comparator/` names exactly the theorems of
`Preprints/`, tier by tier, and that every numbered result of a source in progress is stated in
one tier or listed in `Preprints/<KEY>.todo`.

## End-to-end run

`scripts/verify_all.sh` runs the mechanical steps as one command, prints one table and exits
non-zero if a check fails; the logs stay in `$LOGDIR`.

| scope | builds | where |
|---|---|---|
| `--ci` | `FourierMukai` | CI |
| (none) | `FourierMukai`, `FourierMukaiSpaces` | any session with the `FourierMukaiSpaces` build |
| `--full` | all three; writes `results/VERIFICATION_RUN.md` | the verifier |

`verify_all.sh` runs the Mathlib tier's comparator always, `Spaces/` outside `--ci`, and `Full/`
with `--full`.  `--clean` first deletes `.lake/build` and rebuilds the package from scratch, reusing Mathlib and
AxiomMath's build.  The checks, numbered by the steps of `AGENTS.md`:

1. **build**: each root of the scope; the commit, `lean-toolchain`, the Lean and Lake versions
   and the revisions of `lake-manifest.json` are recorded;
2. **errors and gates**: no error line in any output; no finding beyond the baselines in
   `scripts/` (`check_gates.py`, `runLinter`, `lint_tiers.sh` outside `--ci`, `lint_style.sh`);
   every name of the library written in full is declared in the file or in a module it imports
   (`check_names.py`, on the sources);
3. **axioms and sources**: every flattened `#print axioms` of the audits and pins is within
   `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `admit`, `axiom`, `native_decide`,
   `unsafe`, or `set_option` of the three options above (`scripts/verify_sources.py scan`);
4. **statements**: the pins match;
5. **tags, inputs, docs**: `scripts/tags.py` against the TeX in `manuscripts/` (with `--full`,
   no numbered result untagged); with `--full`, every `…Input` and `…Statement` is proved in
   `FourierMukaiFull` or listed as open (`scripts/verify_sources.py inputs`);
   `scripts/check_docs.py`.

Reading each statement against its source and its proof (step 4 of `AGENTS.md`) and
non-vacuity (step 5) are not mechanical: the orchestrator does them at each merge.

## CI

`ci/ci.yml`, installed by the maintainer as `.github/workflows/ci.yml` in both repositories.  Its
job builds in the public repository only; in the private working repository it is skipped, and
`scripts/verify_all.sh --ci` runs in a session on the head of each pull request before the merge.  It
runs on every pull request, on pushes to `main` that change a file the build reads, and by hand;
a newer run of a branch cancels the older one.  The checkout leaves out AxiomMath's sources; the
job runs `lake exe cache get`, `lake build`, `scripts/verify_all.sh --ci`, the self-tests of
`check_renames.py`, `source_table.py` and `tags.py`, and `lake test`, and uploads the logs when it
fails.  A pull request that changes no file the build reads gets only the checkout, so that the
required check `Build and statement check` always reports.
