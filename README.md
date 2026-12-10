# FourierMukai

AI-assisted formalization in Lean 4, on Mathlib and AxiomMath's formalization of the Stacks
Project, of Fourier–Mukai theory and related topics.

[`FORMALIZATION.md`](FORMALIZATION.md) lists the preprints and other works formalized, and
where each subject lives in [`FourierMukai/`](FourierMukai/).

## Documentation

- [`results/COVERAGE.md`](results/COVERAGE.md): every numbered result of the formalized
  preprints, with its Lean declaration and how the two statements relate.
- [`results/VERIFICATION.md`](results/VERIFICATION.md): what is checked, and how.
- [`results/AXIOMMATH_MAP.md`](results/AXIOMMATH_MAP.md): AxiomMath's definitions that the
  statements depend on, compared with the notions of the preprints.
- [`results/AXIOMMATH_USED.md`](results/AXIOMMATH_USED.md): the modules of AxiomMath that the
  library uses, and what is checked for them; the rest of `StacksProject/` is not used.
- [`AGENTS.md`](AGENTS.md): the rules and style every contribution follows.

The root imports are [`FourierMukai.lean`](FourierMukai.lean) (Mathlib only),
[`FourierMukaiSpaces.lean`](FourierMukaiSpaces.lean) (algebraic spaces) and
[`FourierMukaiFull.lean`](FourierMukaiFull.lean) (the whole library).

## Building

```bash
lake exe cache get                # Mathlib
lake build                        # the modules on Mathlib alone
lake build FourierMukaiSpaces     # algebraic spaces: ~6 700 AxiomMath modules, about an hour
lake build FourierMukaiFull       # everything: ~19 000 AxiomMath modules, ~17 h, 16 GB + 16 GB swap
scripts/verify_all.sh             # builds, axiom audits, pinned statements, tags against the TeX
```

AxiomMath/Stacks is in [`StacksProject/`](StacksProject/) as a Lake path dependency, at upstream's
commit `f56a316` with the corrections listed in
[`results/AXIOMMATH_EDITS.md`](results/AXIOMMATH_EDITS.md); nothing but Mathlib is fetched.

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
