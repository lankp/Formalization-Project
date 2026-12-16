# FourierMukai

AI-assisted formalization in Lean 4, on Mathlib and AxiomMath's formalization of the Stacks
Project, of Fourier–Mukai theory and related topics.

[`FORMALIZATION.md`](FORMALIZATION.md) lists the preprints and other works formalized, and
where each subject lives in [`FourierMukai/`](FourierMukai/).

## Documentation

| file | holds |
|---|---|
| [`results/COVERAGE.md`](results/COVERAGE.md) | every numbered result of the formalized preprints, its declaration, and how the two statements relate |
| [`results/PROGRESS.md`](results/PROGRESS.md) | the counts, generated: results proved, pinned statements and their axioms, distance to the standard |
| [`results/VERIFICATION.md`](results/VERIFICATION.md) | what is checked, where, and how to run it |
| [`results/STACKS_POLICY.md`](results/STACKS_POLICY.md) | how AxiomMath is used and reviewed |
| [`AGENTS.md`](AGENTS.md) | the rules every contribution follows |

## Building

```bash
scripts/setup.sh                  # toolchain, swap, Mathlib's cache
lake build                        # the modules on Mathlib alone
lake build FourierMukaiSpaces     # algebraic spaces: ~6 700 AxiomMath modules, more than an hour
lake build FourierMukaiFull       # everything: ~19 000 AxiomMath modules, ~17 h, 16 GB + 16 GB swap
scripts/verify_all.sh             # the mechanical checks, end to end
```

AxiomMath/Stacks is [`StacksProject/`](StacksProject/), a Lake path dependency at upstream's
commit `f56a316` with the corrections of [`results/AXIOMMATH_EDITS.md`](results/AXIOMMATH_EDITS.md);
nothing but Mathlib is fetched.

## Project charter

This is an experiment in AI-assisted formalization.

- **The preprints are the source of truth.**  A Lean statement may differ from the printed one
  in form and generality, and then its docstring says how it implies the printed statement; a
  weaker rendering is not accepted.
- **Nothing is assumed beyond Mathlib and AxiomMath.**  No `sorry`, no axiom beyond `propext`,
  `Classical.choice` and `Quot.sound`, no theorem taken as a hypothesis.
- **Getting Lean to accept a proof is not success.**  The end state is Mathlib quality: correct
  abstractions, results in their natural generality, reusable lemmas, names that describe
  mathematics, and code that could be offered to Mathlib or AxiomMath as it stands.

## Attribution

- **AxiomMath/Stacks** (<https://github.com/AxiomMath/Stacks>, Axiom Math: Kenny Lau, Brian
  Nugent, Ashvin A. Swaminathan, Yunzhou Xie, with AxiomProver; Apache 2.0), the Lean
  formalization of the Stacks Project on which the foundations on algebraic spaces rest.
- **The Stacks Project** (<https://stacks.math.columbia.edu>, the Stacks project authors, GNU
  Free Documentation Licence), the source of the foundational statements and of their tags
  (`@[stacks XXXX]`).  Its text is not copied.
- **Mathlib** (<https://github.com/leanprover-community/mathlib4>, the Mathlib community,
  Apache 2.0).
- **BridgelandStability** (<https://github.com/mattrobball/BridgelandStability>, Matthew Robert
  Ballard, Apache 2.0): the organization of this repository and of `AGENTS.md`, the review
  command `.claude/commands/mathlib-review.md` and the skill `.claude/skills/improve/` are
  adapted from it.

## Licence

Apache 2.0; see [`LICENSE`](LICENSE).  AxiomMath's code in `StacksProject/` is under its own
[`LICENSE`](StacksProject/LICENSE) (Apache 2.0).
