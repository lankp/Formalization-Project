# Verification

What is checked before a result counts as proved, and where each check runs.  The seven steps
are those of `AGENTS.md`, "Verification Before Anything Is Called Proved"; this file says how
they are run.

## Libraries

| root | contents | build | runs in |
|---|---|---|---|
| `FourierMukai` (default) | the modules on Mathlib alone | `lake build`, minutes with Mathlib's cache | every session, CI |
| `FourierMukaiSpaces` | the modules on AxiomMath's algebraic spaces (`scripts/axiommath/spaces-imports.txt`) | ~6 700 AxiomMath modules, more than an hour the first time | every session with the build |
| `FourierMukaiFull` | the whole library | ~24 700 AxiomMath modules, ~17 h, 16 GB + 16 GB swap | sessions that keep the full build |

Every library uses AxiomMath's theorems by name.  Lean and Mathlib are AxiomMath's (`StacksProject/`, commit
`f56a316` of `upstream`); `lakefile.toml` sets `autoImplicit = false`,
`relaxedAutoImplicit = false` and `maxSynthPendingDepth = 3`.

## Pinned statements

`scripts/check_statements.sh` (`--spaces`, `--full`) re-elaborates the `#check`s and
`#print axioms` of `FourierMukaiTest/StatementCheck*.lean` and compares them with
`results/statement-baseline*.txt`, so a weakened statement or a new axiom fails even when every
proof compiles.  `results/PROGRESS.md` lists the pins.

## Comparator

`Preprints/<KEY>.lean` states the numbered results of a preprint with `sorry`;
`FourierMukaiTest/Comparator/<KEY>.lean` proves each from the library's theorems;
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

The definitions behind the statements are those of the `Defs.lean` files and those of the modules
which these import.  Five of the latter are named in the statements themselves, all of [Lan26l]:
`Scheme.sectionsAlgebra`, `SheafOfModules.GradedAlgebra.doubleDegrees`,
`DerivedCategory.homologyExtendIso`, `DerivedCategory.homologyShiftSingleIso` and
`Functor.extendToMapDerivedCategory`.  [`artifacts/trusted-base/`](../artifacts/trusted-base/README.md)
lists all of them, computed from the compiled statements; `scripts/check_preprints.py` prints the
imports of the `Defs.lean` files that are not such files themselves.

`python3 scripts/check_challenge_terms.py comparator/Full/<KEY>.json`, run on built modules before a
long comparator run, checks in about two minutes that each statement, and every constant it rests
on, is the same term in the challenge and in the solution; it names what differs, and the script's
`--help` says how to repair it.

A run can be cut into pieces, so that a restart costs one piece.  `scripts/comparator_pieces.py` exports
the constants on which the statements and their proofs rest, in an order in which each uses only earlier
ones.  Lake's comparator compares the statements and the axioms once, on these exports.  Lean's
`leanchecker` then checks one interval of the list at a time, in a file in which the theorems outside the
interval are axioms with the same type; inductive types are never replaced, and definitions only as said
below.  When the accepted intervals cover the list, every constant is type-correct over the three standard
axioms, which is the conclusion of one run.  Beyond a run of the comparator this trusts the script: that the
order is as said, that only theorems and the definitions named in the record are replaced, by axioms of the
same type, and that the intervals cover the list.

A definition can be closed for one piece: it stands there with its type only, and the script counts the
piece only if the definition itself is accepted, with its body, in another piece.  This is sound, because
what the kernel accepts without the body stays correct with it: the body only adds equalities that hold by
definition.

```bash
python3 scripts/comparator_pieces.py check comparator/Full/GL26b.json .scratch/pieces/GL26b
```

exports, compares, checks in 12 pieces and reports; given again after an interruption, it goes on where it
stopped.  It has succeeded when it ends with `every constant is checked, all accepted`.  A last argument
sets another number of pieces.  [`VERIFICATION_RUN.md`](VERIFICATION_RUN.md) says for each preprint of the
third tier whether it was checked in one run or in how many pieces.

The run of `comparator/Full/Lan26l.json` takes about nine and a half hours and 28.5 GB of memory and
swap together: seven of its statements, Theorem 1.2 among them, rest on AxiomMath's
`AlgebraicGeometry.toMeromorphicSectionPresheaf_comp_genericPointComparisonPresheaf`, for which the
kernel needs about 21 GB.  A container with 16 GB of memory needs 18 GB of swap for it, more than the
16 GB that `scripts/axiommath/swap.sh` makes.  The other eight statements take less than an hour; a
copy of the configuration with fewer `theorem_names` checks a part.  In pieces the same configuration needs
at most 11.5 GB for a piece and about six and a half hours in the kernel.

## End-to-end run

`scripts/verify_all.sh` runs the mechanical steps as one command, prints one table and exits
non-zero if a check fails; the logs stay in `$LOGDIR`.

| scope | builds | where |
|---|---|---|
| `--ci` | `FourierMukai` | CI |
| (none) | `FourierMukai`, `FourierMukaiSpaces` | any session with the `FourierMukaiSpaces` build |
| `--full` | all three; writes `results/VERIFICATION_RUN.md` | the verifier |

`verify_all.sh` runs the Mathlib tier's comparator always, `Spaces/` outside `--ci`, and `Full/`
with `--full`.  The third tier can also be checked in runs of its own; `results/VERIFICATION_RUN.md` then has a
section for them, written from their records.  `--clean` first deletes `.lake/build` and rebuilds the
package from scratch, reusing Mathlib and AxiomMath's build.  The checks, numbered by the steps of `AGENTS.md`:

1. **build**: each root of the scope; the commit, `lean-toolchain`, the Lean and Lake versions
   and the revisions of `lake-manifest.json` are recorded;
2. **errors and gates**: no error line in any output; no finding beyond the baselines in
   `scripts/` (`check_gates.py`, `runLinter`, `lint_tiers.sh` outside `--ci`, `lint_style.sh`);
   every name of the library written in full is declared in the file or in a module it imports,
   and the declarations named in `COVERAGE.md` and `TAGS.md` exist (`check_names.py`, on the
   sources);
3. **axioms and sources**: every flattened `#print axioms` of the audits and pins is within
   `propext`, `Classical.choice`, `Quot.sound`; no `sorry`, `admit`, `axiom`, `native_decide`,
   `unsafe`, or `set_option` of the three options above (`scripts/verify_sources.py scan`);
4. **statements**: the pins match; the pages of `results/main-theorems/` quote the printed and the
   Lean statements as they stand (`check_main_theorems.py`); the quotations `Source statement: …` of
   the docstrings agree with the TeX in `manuscripts/` (`check_quotes.py`);
5. **tags, inputs, docs**: `scripts/tags.py` against the TeX in `manuscripts/` (with `--full`,
   no numbered result untagged); no
   `…Input` or `…Statement` is a hypothesis (`scripts/verify_sources.py inputs`);
   `scripts/check_docs.py`.

The checks that read only text (`check_names.py`, `verify_sources.py`, `check_preprints.py`,
`check_main_theorems.py`, `check_quotes.py`, `tags.py`, `check_docs.py`) and the comparison of the
pins (`check_statements.sh`) have a `--self-test`, which `verify_all.sh` runs with them: it plants a
defect of each kind they are there to find, and expects it to be reported. A check that finds no
file to read fails.

Reading each statement against its source and its proof (step 4 of `AGENTS.md`) and
non-vacuity (step 5) are not mechanical: they are done at each merge.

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
