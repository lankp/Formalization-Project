# Verification

What is checked before a result counts as proved, and where each check runs.

## Libraries

`FourierMukai/` is built in three tiers, each with its root file
([`FORMALIZATION.md`](../FORMALIZATION.md), "The three libraries"):

| root | contents | build | where it runs |
|---|---|---|---|
| `FourierMukai` (default target) | the modules on Mathlib alone: categorical preliminaries, weak approximability (LP26 §§2–4 and Theorem 1.1), spherical twists, the older scheme layer | `lake build` (~4 min with the Mathlib cache) | every session, CI |
| `FourierMukaiSpaces` | the modules on AxiomMath's algebraic spaces (`scripts/axiommath/spaces-imports.txt`); an AxiomMath theorem beyond these imports is a tagged hypothesis (`…Input : Prop`, AxiomMath's statement verbatim, with its Stacks tag) in a file `…Inputs.lean` | `lake build FourierMukaiSpaces` (~6 700 AxiomMath modules; more than an hour the first time) | every session |
| `FourierMukaiFull` | the whole library: the modules `…Discharge.lean` prove each tagged hypothesis by the AxiomMath theorem it names, so the results hold with nothing assumed | `lake build FourierMukaiFull` (~19 000 AxiomMath modules, ~12 h, peak ~25 GB: 16 GB swap, `vm.max_map_count=262144`; the Proj/Chart/Twist cluster with `LEAN_NUM_THREADS=1`) | a persistent session that keeps the full AxiomMath build (the verifier) |

Toolchain: Lean and Mathlib `v4.35.0`, AxiomMath's (the code in `StacksProject/`, commit
`f56a316` of `upstream`).  The project compiles with `autoImplicit = false`,
`relaxedAutoImplicit = false`, `maxSynthPendingDepth = 3`.

## The seven checks (AGENTS.md)

A result is proved only after all of:

1. its module compiles, exit 0;
2. no `error` in the output;
3. no `sorryAx`; the flattened `#print axioms` sets (`FourierMukaiTest/Audit.lean`,
   `FourierMukaiTest/AuditSpaces.lean`) are within `propext`, `Classical.choice`, `Quot.sound`;
4. the statement is read against the source (for a manuscript, the authors' current version in
   `manuscripts/`; for the literature, the cited statement) and the proof is read;
5. **non-vacuity**: every hypothesis-carrying notion is shown satisfiable by an example;
6. the whole project builds;
7. the pinned statements still match (below).

Workers run them on their branch; the orchestrator re-runs 1–3 and 5–7 on the merge (for
`FourierMukaiFull`, the full build of the persistent verifier is the check of record) and does
step 4 itself.

## Pinned statements

`scripts/check_statements.sh` re-elaborates a file of `#check`s and `#print axioms` and compares
it with a recorded baseline, so a weakened statement or a new axiom fails even when every proof
compiles.  Only the orchestrator re-records a baseline (`--update`): for additions it has
checked, and for renames once `scripts/check_renames.py` shows that the new baseline is the old
one under the rename table.

| command | file | baseline | pinned |
|---|---|---|---|
| `scripts/check_statements.sh` | `FourierMukaiTest/StatementCheck.lean` | `results/statement-baseline.txt` | 18 |
| `scripts/check_statements.sh --spaces` | `FourierMukaiTest/StatementCheckSpaces.lean` | `results/statement-baseline-spaces.txt` | 15 |
| `scripts/check_statements.sh --full` | `FourierMukaiTest/StatementCheckFull.lean` | `results/statement-baseline-full.txt` | 668 |

## End-to-end run

`scripts/verify_all.sh` runs the seven steps of `AGENTS.md` ("Verification before anything is
called proved") as one command, prints one summary table (step, check, result, counts) and exits
non-zero if any check fails; the logs stay in `$LOGDIR`.  Three scopes:

* `scripts/verify_all.sh`: `FourierMukai` and `FourierMukaiSpaces`, with their audits and
  statement checks; every session with the `FourierMukaiSpaces` build can run it;
* `scripts/verify_all.sh --full`: also `FourierMukaiFull`, on a machine with the full AxiomMath
  build (the verifier); it writes the table to `results/VERIFICATION_RUN.md`;
* `scripts/verify_all.sh --ci`: the default target only, as CI runs it (`FourierMukaiSpaces` is
  too large for CI).

`--clean` first removes `.lake/build` (all of the package's oleans, ileans, traces and IR) and
fetches Mathlib's cache, so that the libraries are rebuilt from scratch; `.lake/packages`
(Mathlib and its dependencies) and AxiomMath's build in `StacksProject/.lake/build` (rebuilt by
Lake where a trace does not match) are reused.  The checks:

1. **build**: `lake build`, `lake build FourierMukaiSpaces`, with `--full` `lake build
   FourierMukaiFull`; the commit (which fixes AxiomMath's code too), `lean-toolchain`, the Lean and
   Lake versions and every revision of `lake-manifest.json` are recorded;
2. **errors**: no error line in any build, audit or statement-check output; **gates**: no new
   finding beyond the baselines in `scripts/` (`scripts/check_gates.py` on the build logs,
   `lake exe runLinter`, `lake exe lint-style` over the three roots; `AGENTS.md`, "Checks");
3. **axioms**: `FourierMukaiTest/Audit.lean` and `FourierMukaiTest/AuditSpaces.lean` are
   elaborated, and every flattened `#print axioms` of them and of the statement checks (with
   `--full`, the pins of `FourierMukaiTest/StatementCheckFull.lean`) is within `propext`,
   `Classical.choice`, `Quot.sound`, with no `sorryAx`; **sources**: no `sorry`, `admit`,
   `axiom`, `native_decide`, `unsafe` or `set_option` of `autoImplicit`, `relaxedAutoImplicit`,
   `maxSynthPendingDepth` outside comments and strings (`scripts/verify_sources.py scan`);
4. **statements**: `scripts/check_statements.sh` (default and `--spaces`; `--full` with
   `--full`) regenerates the statement baselines into `$LOGDIR` and requires them identical to
   `results/statement-baseline*.txt`;
5. **tags**: `scripts/tags.py` on the libraries built, against the numbered results of the TeX
   in `manuscripts/`: no unknown key, bad label, duplicate or unlabelled result, and with
   `--full` no untagged result either (every numbered result of the formalized manuscripts has its
   declaration with the statement as printed); **inputs** (with `--full`):
   every `def …Input : Prop` and `def …Statement : Prop` of `FourierMukaiSpaces` is proved,
   unconditionally, by a named declaration of `FourierMukaiFull`, or is listed as open in
   `COVERAGE.md`/`TODO.md` (`scripts/verify_sources.py inputs`); **docs**: `check_docs.py`
   (links, paths, `TODO.md` and `PROGRESS.md` up to date).

The step numbers are those of `AGENTS.md`; reading the proofs and the statements against the
manuscripts (step 4 there) and non-vacuity (step 5) are not mechanical, and are done at each
merge.

## CI

`ci/ci.yml` is the workflow, installed by the maintainer as `.github/workflows/ci.yml` (from
`name: CI` onwards) in the private working repository and in the public one, since the agents'
GitHub connection cannot write workflows; until it is installed, no check runs on GitHub.  Runs
in the private repository spend Actions minutes, so the workflow keeps them few:

| when | what |
|---|---|
| every pull request; a push to `main` that changes a file other than Markdown, `ci/`, `coordination/` and AxiomMath's sources (`StacksProject/` except its `lakefile.toml`, `lake-manifest.json` and `lean-toolchain`); a run started by hand | the job below (for a pull request that changes no such file, only the checkout, so that the required check always reports); a newer run of the same branch cancels the older one |
| checkout | everything but `StacksProject/StacksCore/` and `StacksProject/StacksFrontier/` (a sparse checkout: AxiomMath's sources are not needed by the default libraries) |
| build | `lake exe cache get`, `lake build`, with the package's oleans cached between runs |
| checks | `scripts/verify_all.sh --ci`, every check blocking, the gates included; the self-tests of `scripts/check_renames.py`, `scripts/source_table.py` and `scripts/tags.py` |
| tests | `lake test` |
| logs | the logs of `verify_all.sh`, uploaded only when the job fails (kept 7 days) |

`FourierMukaiSpaces` and `FourierMukaiFull` are too large for CI and are checked as above.
