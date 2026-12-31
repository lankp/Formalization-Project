# Verification

What is checked, and how to run it.  [`VERIFICATION_RUN.md`](VERIFICATION_RUN.md) records the last complete run;
[`README.md`](../README.md#building) describes the tiers.

## The checks

| Command | Covers |
|---|---|
| `scripts/verify_all.sh --ci` | first tier; runs in CI (`ci/ci.yml`) on pull requests and pushes to `main` |
| `scripts/verify_all.sh` | first and second tier |
| `scripts/verify_all.sh --full` | everything; writes `results/VERIFICATION_RUN.md` |
| `scripts/verify_all.sh --full --pieces=DIR` | the same, with the third tier's comparator read from the records in `DIR` |

A check that fails or did not run fails the run.

1. **Build**: every module compiles.
2. **Linters**: no error, and no finding beyond the baselines in `scripts/`.
3. **Axioms**: only `propext`, `Classical.choice` and `Quot.sound`; no `sorry`, `admit`, `axiom`,
   `native_decide` or `unsafe`.
4. **Statements**: the comparator accepts each preprint; the pinned statements
   (`results/statement-baseline*.txt`) are unchanged; quotations agree with the TeX.
5. **Tags and documents**: every numbered result has its theorem or is listed as open; no theorem is a hypothesis; links, counts
   and generated files are right.

By reading, not by machine: each statement and proof against its source, and that hypotheses can be satisfied.

## Comparator

For each preprint `<KEY>`, `preprints/<KEY>.lean` states the results with `sorry`,
`test/Comparator/<KEY>.lean` proves each from the library, and Lake's comparator, configured by
`comparator/<KEY>.json`, checks that the statements agree and the proofs are complete.  The second and third
tiers are in `Spaces/` and `Full/` of these folders.  It needs `bubblewrap` and ends with
`Your solution is okay!`.

```bash
lake build preprints DerivedCategoriesAndAlgebraicGeometryComparator
lake comparator --config comparator/LP26.json
```

| Tier | Libraries to build | Time for one preprint, 4 cores | Memory |
|---|---|---|---|
| first | `preprints`, `DerivedCategoriesAndAlgebraicGeometryComparator` | half a minute | 4 GB |
| second | `preprintsSpaces`, `DerivedCategoriesAndAlgebraicGeometryComparatorSpaces` | one minute | 3 GB |
| third | `preprintsFull`, `DerivedCategoriesAndAlgebraicGeometryComparatorFull` | 3 to 13 hours | 12 GB |

`scripts/check_challenge_terms.py comparator/Full/<KEY>.json` finds a statement that differs in two minutes,
before a long run.

`preprints/<KEY>.todo` lists the results that are not stated there, each with a reason:

| Reason | Meaning |
|---|---|
| `open` | the library does not prove it as printed |
| `ready` | the library proves it; its statement is not written there yet |
| `nothing to state` | a remark, or a part of one, without a mathematical statement |
| `definition` | it only recalls a definition |

Definitions, setups, notation, numbered equations and questions are not listed.

### In pieces

The third tier can be checked in pieces, so that an interruption costs one piece.  It needs up to 10 GB of disk:

```bash
python3 scripts/comparator_pieces.py check comparator/Full/GL26b.json .scratch/pieces/GL26b
```

The same command resumes.  It ends with `every constant is checked, all accepted`.

- **Method.**  The constants are listed, each after those it uses.  The kernel checks one interval of the list
  at a time, with the theorems outside it as axioms of the same type.  A definition may stand with its type
  only, if another piece accepts it with its body; `scripts/comparator-closed.tsv` lists the theorems that
  need this, and `plan` gives each a piece of its own.  When the intervals cover the list, every constant is checked.
- **Trust.**  Beyond one run, the script: the order, the replacements and the cover.
- **`gather`** joins the records of several machines, made from the same sources and the same export.  From
  other sources, as after a change of comments, it takes the pieces if the export is the same file.
- **`joint`** checks several preprints together; `paper` then compares each preprint's own export with the
  joint one, and checks what differs.  A preprint counts as checked only with both.
- **`since`** skips a constant if it and all it uses, proofs included, are the same in an earlier complete record.
- **`table`** writes what `since` needs of a complete record to one small file, for a machine without the old export.
