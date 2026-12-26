# Derived Categories and Algebraic Geometry in Lean

A Lean 4 formalization of topics in commutative algebra, algebraic geometry, singularity theory and
derived categories.  It is AI-assisted and free for others to use.

## Objectives

- **Verify** research papers in these subjects: every numbered result, with its proof, checked by Lean.
- **Build one library**, ordered by subject after the Stacks Project, that later papers and other people can use.
- **Keep it lean**: only what the papers need.

## What we do

We start from the TeX of a paper.  Each numbered result becomes a Lean theorem whose statement implies the
printed one, and whose proof follows the printed proof.  What the proofs need and the libraries lack is
formalized too.  [`FORMALIZATION.md`](FORMALIZATION.md) lists the papers and what is left out.

## How we do it

1. List what the paper needs.
2. Use what this library and Mathlib have.
3. Take what is missing from AxiomMath's formalization of the Stacks Project, if it is there.
4. Write the rest.
5. Verify: Lean checks the proofs; the statements are read against the paper.
6. Publish.

Nothing is assumed beyond Mathlib and AxiomMath: no `sorry`, no added axiom, no theorem taken as a hypothesis.

## Where to look

| Read | for |
|---|---|
| [`FORMALIZATION.md`](FORMALIZATION.md) | the papers, the table of contents, and where each subject is |
| [`results/main-theorems/`](results/main-theorems/README.md) | how to read a Lean statement |
| [`results/COVERAGE.md`](results/COVERAGE.md) | every numbered result and its Lean theorem |
| [`results/VERIFICATION.md`](results/VERIFICATION.md) | what is checked, and how |
| [`AGENTS.md`](AGENTS.md) | the rules for contributions |

The Lean package is named `FourierMukai`.

## Building

You need Linux on x86-64 with `git`, `curl`, and `python3` with `pip`.

```bash
git clone https://github.com/lankp/Formalization-Project && cd Formalization-Project
scripts/setup.sh                      # Lean, Mathlib's cache; as root also swap
export PATH="$HOME/.elan/bin:$PATH"
lake build                            # first tier
```

| Tier | Command | Needs | First build |
|---|---|---|---|
| first: Mathlib alone | `lake build` | 15 GB of disk | minutes |
| second: algebraic spaces | `lake build FourierMukaiSpaces` | about 6 700 AxiomMath modules | more than an hour |
| third: everything | `lake build FourierMukaiFull` | 30 GB of disk, 16 GB of memory, 16 GB of swap | about 17 hours |

`scripts/axiommath/resume_build.sh start FourierMukaiFull` builds in the background and can be resumed.

## How to check this formalization

**Does a statement say what the paper says?**  A reader must judge this.  [`Preprints/`](Preprints/)
states the results without proofs (`sorry` marks the place), in up to three files for each preprint, one
for each tier: `Preprints/`, `Preprints/Spaces/`, `Preprints/Full/`.  Search for the number, such as
"Lemma 3.5"; the printed text stands above the Lean statement.  `Preprints/<KEY>.todo` names what is not
stated there.  Numbers follow the TeX in
[`manuscripts/`](manuscripts/), which is newer than arXiv.
[How to read a statement](results/main-theorems/README.md) needs no knowledge of Lean.

**Is it proved?**  The computer checks this.  Lake's comparator confirms that each statement is proved
from Lean's three standard axioms.  For [LP26], first tier:

```bash
sudo apt-get install -y bubblewrap
lake build Preprints.LP26 FourierMukaiTest.Comparator.LP26
lake comparator --config comparator/LP26.json     # ends with "Your solution is okay!"
```

[`results/VERIFICATION.md`](results/VERIFICATION.md) covers the other tiers.

**What must be trusted?**  Lean's kernel, the comparator, and the definitions the statements use: about
1 500 of this library and 3 100 of AxiomMath.  [The list](artifacts/trusted-base/README.md) says how each
was read.

## Attribution

- **AxiomMath/Stacks** (<https://github.com/AxiomMath/Stacks>, Apache 2.0), by Axiom Math: Kenny Lau, Brian
  Nugent, Ashvin A. Swaminathan and Yunzhou Xie, with AxiomProver.  The foundations on algebraic spaces rest
  on this Lean formalization of the Stacks Project.  **The copy in [`StacksProject/`](StacksProject/) is
  modified**: 108 files are changed and 21 added, listed in
  [`results/AXIOMMATH_EDITS.md`](results/AXIOMMATH_EDITS.md).
- **The Stacks Project** (<https://stacks.math.columbia.edu>, the Stacks project authors, GNU Free
  Documentation Licence): the source of the foundational statements and their tags.  Its text is not copied.
- **Mathlib** (<https://github.com/leanprover-community/mathlib4>, the Mathlib community, Apache 2.0).
- **BridgelandStability** (<https://github.com/mattrobball/BridgelandStability>, Matthew Robert Ballard,
  Apache 2.0): the organization of this repository, `AGENTS.md`, `.claude/commands/mathlib-review.md` and
  `.claude/skills/improve/` are adapted from it.

## Licence

Apache 2.0: [`LICENSE`](LICENSE), and for AxiomMath's code [`StacksProject/LICENSE`](StacksProject/LICENSE).
