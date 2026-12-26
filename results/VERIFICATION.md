# Verification

What is checked, and how to run it.  [`VERIFICATION_RUN.md`](VERIFICATION_RUN.md) records the last complete run.

## Libraries

| Root | Contents | First build |
|---|---|---|
| `FourierMukai` | first tier: Mathlib alone | minutes, with Mathlib's cache |
| `FourierMukaiSpaces` | second tier: AxiomMath's algebraic spaces, about 6 700 modules | more than an hour |
| `FourierMukaiFull` | third tier: the whole library, about 24 700 AxiomMath modules | about 17 hours, 16 GB of memory and 16 GB of swap |

## The complete run

`scripts/verify_all.sh` runs all mechanical checks, prints a table, and fails if one fails.

| Command | Tiers |
|---|---|
| `scripts/verify_all.sh --ci` | first |
| `scripts/verify_all.sh` | first and second |
| `scripts/verify_all.sh --full` | all; writes `results/VERIFICATION_RUN.md` |
| `scripts/verify_all.sh --full --pieces=DIR` | all; reads the third tier's comparator from the records in `DIR` |

With `--pieces`, a record counts only if it is complete and made from the same sources; a preprint without one
is reported as NOT RUN, and the run fails.  `--clean` rebuilds the package first.  The checks, by the steps of
`AGENTS.md`:

1. **Build**: each root of the scope.
2. **Errors and linters**: no error, and no finding beyond the baselines in `scripts/`; every name written in the
   text exists.
3. **Axioms**: only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, `admit`, `axiom`,
   `native_decide` or `unsafe`.
4. **Statements**: the pinned statements are unchanged; quotations of the papers agree with the TeX.
5. **Tags and documents**: every numbered result has its theorem; no theorem is a hypothesis; links and
   generated files are right.

The checks of texts and pins have a `--self-test`, which plants defects and expects them to be found.  Not
mechanical: reading each statement and proof against its source, and showing that hypotheses can be satisfied.
Both are done at each merge.

## Pinned statements

`scripts/check_statements.sh` (`--spaces`, `--full`) compares the statements and axioms of the headline results
with `results/statement-baseline*.txt`.  A weakened statement fails even when every proof compiles.

## Comparator

For each preprint `<KEY>`:

- `Preprints/<KEY>.lean` states the results with `sorry`;
- `FourierMukaiTest/Comparator/<KEY>.lean` proves each from the library;
- `comparator/<KEY>.json` configures Lake's comparator, which needs `bubblewrap`.

The second and third tiers are in `Spaces/` and `Full/` of these folders.  A run ends with
`Your solution is okay!`.

```bash
lake build Preprints FourierMukaiComparator
lake comparator --config comparator/LP26.json
lake build PreprintsSpaces FourierMukaiComparatorSpaces
lake comparator --config comparator/Spaces/LP26.json
lake build PreprintsFull FourierMukaiComparatorFull
lake comparator --config comparator/Full/LP26.json
```

The only warnings to expect are those for `sorry` in `Preprints/`.  On 4 cores:

| Tier | Time for one preprint | Memory |
|---|---|---|
| first | half a minute | 4 GB |
| second | one minute ([LP26]) | 3 GB |
| third | 3 hours ([LP26]); 6½ to 13 hours in pieces | 12 GB |

`scripts/check_preprints.py` checks that `Preprints/` imports only Mathlib, AxiomMath and `Defs.lean` files, and
that each numbered result is stated or listed in `Preprints/<KEY>.todo`.
`scripts/check_challenge_terms.py comparator/Full/<KEY>.json` finds in two minutes a statement that differs
between the two sides, before a long run.  [The trusted base](../artifacts/trusted-base/README.md) lists the
definitions behind the statements.

### In pieces

A run of the third tier can be cut into pieces, so that a restart costs one piece.  This needs up to 10 GB of disk:

```bash
python3 scripts/comparator_pieces.py check comparator/Full/GL26b.json .scratch/pieces/GL26b
```

The same command resumes after an interruption.  It ends with `every constant is checked, all accepted`.

- **How.**  The script lists the constants, each after those it uses.  The comparator compares statements and
  axioms once; `leanchecker` then checks one interval of the list at a time, with the theorems outside it as
  axioms of the same type.
- **Why it suffices.**  When the accepted intervals cover the list, every constant is checked, as in one run.
  A definition may stand in a piece with its type only, if another piece accepts it with its body: a body only
  adds equalities that hold by definition.
- **What it trusts beyond one run.**  The script: the order, the replacements and the cover.
- **Several machines** can share the pieces; `comparator_pieces.py gather` joins records of the same sources and
  the same export.
- **Several preprints** can be checked together (`joint`), each shared constant once.  `paper` then compares
  each constant of one preprint's own export with the joint one, and checks again what differs or is missing.  A
  preprint counts as checked only with both.

## CI

The maintainer installs `ci/ci.yml` as `.github/workflows/ci.yml`.  In the public repository it runs
`scripts/verify_all.sh --ci`, `lake test` and the self-tests of the scripts, on pull requests and on pushes to
`main` that change a file the build reads.  In the private working repository a session runs
`scripts/verify_all.sh --ci` before each merge.
