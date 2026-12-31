# Formalization Project

A Lean 4 formalization of topics in commutative algebra, algebraic geometry, singularity theory and
derived categories.  It is AI-assisted and free for others to use.

Project site: <https://formalization-project.github.io/>

## Objectives

- **Verify** research papers in these subjects: every numbered result, with its proof, checked by Lean.
- **Build one library**, ordered by subject after the Stacks Project, for later papers and other people.
- **Keep it lean**: only what the papers need.

## How we do it

1. Start from the TeX of a paper, and list what it needs.
2. Use what this library and Mathlib have.
3. Take what is missing from AxiomMath's formalization of the Stacks Project, if it is there.
4. Write the rest: each numbered result becomes a Lean theorem that implies it, with the printed proof.
5. Verify: Lean checks the proofs; the statements are read against the paper.
6. Publish.

Nothing is assumed: no `sorry`, no axiom beyond Lean's three standard ones, no theorem taken as a hypothesis.

## Where to look

| Read | for |
|---|---|
| [`FORMALIZATION.md`](FORMALIZATION.md) | the papers, and where each subject is |
| [`results/COVERAGE.md`](results/COVERAGE.md) | every numbered result and its Lean theorem |
| [`results/READING.md`](results/READING.md) | how to read a Lean statement |
| [`results/VERIFICATION.md`](results/VERIFICATION.md) | what is checked, and how |
| [`AGENTS.md`](AGENTS.md) | the rules for contributions |

## Building

You need Linux on x86-64 with `git`, `curl`, and `python3` with `pip`.

```bash
git clone https://github.com/lankp/Formalization-Project && cd Formalization-Project
scripts/setup.sh                      # Lean, Mathlib's cache; as root also swap
export PATH="$HOME/.elan/bin:$PATH"
lake build                            # first tier
```

| Tier | Command | First build |
|---|---|---|
| first: Mathlib alone | `lake build` | minutes |
| second: algebraic spaces | `lake build DerivedCategoriesAndAlgebraicGeometrySpaces` | 2 to 3 hours |
| third: everything | `lake build DerivedCategoriesAndAlgebraicGeometryFull` | 6 to 8 hours |

The first tier needs 15 GB of disk; the third 30 GB of disk, 16 GB of memory and 16 GB of swap.
`scripts/axiommath/resume_build.sh start <Target>` builds in the background; an interrupted build resumes.

## How to check this formalization

**Does a statement say what the paper says?**  A reader must judge this; it needs no knowledge of Lean
([how to read a statement](results/READING.md)).  [`preprints/`](preprints/) states the results without
proofs (`sorry` marks the place), in one file for each preprint and tier: `preprints/`, `preprints/Spaces/`,
`preprints/Full/`.  Search for the number, such as "Lemma 3.5"; the printed text stands above the Lean
statement.  Numbers follow the TeX in [`manuscripts/`](manuscripts/).  `preprints/<KEY>.todo` names what is
not stated.

**Is it proved?**  The computer checks this.  Lake's comparator confirms that each statement is proved
from Lean's three standard axioms.  For [LP26], first tier:

```bash
sudo apt-get install -y bubblewrap
lake build preprints.LP26 Comparator.LP26
lake comparator --config comparator/LP26.json     # ends with "Your solution is okay!"
```

[`results/VERIFICATION.md`](results/VERIFICATION.md) covers the other tiers.

**What must be trusted?**  Lean's kernel, the comparator, and the definitions the statements use:
[the list](artifacts/trusted-base/README.md) counts them and explains the main ones written for this library.

## Attribution

- **AxiomMath/Stacks** (<https://github.com/AxiomMath/Stacks>, Apache 2.0), by Axiom Math: Kenny Lau, Brian
  Nugent, Ashvin A. Swaminathan and Yunzhou Xie, with AxiomProver.  The foundations on algebraic spaces rest
  on this Lean formalization of the Stacks Project.  **What the library needs of it stands in
  [`library/`](library/), modified**: the head of each file names its origin and says how it was changed.
- **The Stacks Project** (<https://stacks.math.columbia.edu>, the Stacks project authors, GNU Free
  Documentation Licence): the source of the foundational statements and their tags.  Its text is not copied.
- **Mathlib** (<https://github.com/leanprover-community/mathlib4>, the Mathlib community, Apache 2.0).
- **BridgelandStability** (<https://github.com/mattrobball/BridgelandStability>, Matthew Robert Ballard,
  Apache 2.0): the organization of this repository, `AGENTS.md`, `.claude/commands/mathlib-review.md` and
  `.claude/skills/improve/` are adapted from it.

## Licence

Apache 2.0: [`LICENSE`](LICENSE), also for AxiomMath's code.
