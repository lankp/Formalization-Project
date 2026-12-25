# What is formalized

The preprints this project formalizes, the results of other works it formalizes on the way, and
where each subject lives in [`FourierMukai/`](FourierMukai/).  The TeX of each preprint, in the
authors' current version, is in [`manuscripts/`](manuscripts/); every source is registered in
[`sources.toml`](sources.toml).

## Preprints

| Key | Preprint | State |
|---|---|---|
| GL26 | Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for algebraic spaces*, [arXiv:2609.01298](https://arxiv.org/abs/2609.01298) | formalized, except the remarks and examples of [`results/TODO.md`](results/TODO.md) |
| LP26 | Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*, [arXiv:2610.22161](https://arxiv.org/abs/2610.22161) | formalized |
| GL26b | Elías Guisado Villalgordo and Pat Lank, *Remarks on Fourier–Mukai invariances*, [arXiv:2611.21703](https://arxiv.org/abs/2611.21703) | in progress: Lemmas 5.1–5.4 (smooth morphisms of algebraic spaces) |
| Lan26g | Pat Lank, *Germwise singular Fourier–Mukai partnerships*, [arXiv:2610.29944](https://arxiv.org/abs/2610.29944) | in progress: Lemmas 4.6, 4.7 (bounded coherent complexes) |
| Lan26k | Pat Lank, *Krull dimension is a Fourier–Mukai invariant*, [arXiv:2611.41136](https://arxiv.org/abs/2611.41136) | in progress: dimension, local depth, Cohen–Macaulay spaces, orthogonal decompositions |
| Lan26l | Pat Lank, *Local complete intersections are derived invariant*, [arXiv:2612.01393](https://arxiv.org/abs/2612.01393) | formalized |
| GVLMRP25 | Elías Guisado Villalgordo, Pat Lank, Kabeer Manali Rahul and Nebojsa Pavic, *Fiberwise criteria for Fourier–Mukai equivalences*, [arXiv:2512.16503](https://arxiv.org/abs/2512.16503) | cited by the others; its text is here so that citations are read from it |

**Formalized** means that every numbered result has a tagged declaration whose statement implies
the printed one, with no `sorry` and no axiom beyond `propext`, `Classical.choice` and
`Quot.sound`.  The only results left out are the remarks with nothing to state (commentary,
citations, announcements; status **N** in `results/COVERAGE.md`) and the open questions the
preprints raise.
[`results/COVERAGE.md`](results/COVERAGE.md) lists each result with its declaration and how the
two statements relate; [`results/TODO.md`](results/TODO.md) lists what remains to bring them to
the form of [`AGENTS.md`](AGENTS.md).  **Planned** means that the TeX is here and no Lean is
written yet.

- **GL26.**  For proper flat morphisms $f_i\colon Y_i \to S$ of Noetherian algebraic spaces and
  a kernel $K \in D^b_{\mathrm{coh}}(Y_1 \times_S Y_2)$, the Fourier–Mukai locus of $K$ is open
  and commutes with arbitrary base change, and so is the full-faithfulness locus when $K$ is
  relatively perfect over both factors.  On the way: relative perfectness and relative
  quasi-perfectness over algebraic spaces, fibrewise criteria for integral transforms, and the
  autoequivalence given by the ideal sheaf of the diagonal of an elliptic fibration.
- **LP26.**  Weak approximability glues along a recollement of compactly generated triangulated
  categories exactly when $\mathrm{Hom}(G', G'[n]) = 0$ for $n \gg 0$, for a compact generator
  $G'$ of the middle term; hence $D_{\mathrm{qc},Z}(X)$ is weakly approximable for a
  quasi-compact quasi-separated algebraic space $X$.
- **GL26b.**  For proper flat Fourier–Mukai $S$-partners, smoothness and Gorensteinness are
  invariant, and the kernel is perfect exactly when the families are smooth.
- **Lan26g.**  The loci where an integral transform is fully faithful or an equivalence on
  singularity categories are open and compatible with étale base change; the ideal sheaf of the
  diagonal gives an autoequivalence of the singularity category that detects regularity of the
  base.
- **Lan26k.**  Fourier–Mukai partners proper over a field have the same Krull dimension and the
  same depths at closed points, and one is Cohen–Macaulay exactly when the other is; likewise
  fibrewise in proper flat families.
- **Lan26l.**  A proper scheme over a field is a local complete intersection exactly when the
  self-extensions of its objects grow polynomially; hence local complete intersections are
  invariant under derived equivalence, and syntomicity under Fourier–Mukai $S$-partnership.

## Other works

[`results/LITERATURE.md`](results/LITERATURE.md) lists the results of other works that the
proofs need and Mathlib and AxiomMath lack, with their declarations;
[`results/AXIOMMATH_TAGS.md`](results/AXIOMMATH_TAGS.md) gives what AxiomMath provides for each
Stacks tag the preprints cite.

## Where the subjects are

One folder per subject, with the sections of the preprints it formalizes.

| Folder | Subject | Sources |
|---|---|---|
| `CategoricalPreliminaries/` | compact generation, thick subcategories, mates and their calculus, the 2-category of triangulated categories | GL26 §2.1, §7.1, App. B, App. C |
| `AlgebraicSpace/` | derived categories of algebraic spaces: affine and étale-local arguments, internal hom, supports, points; smooth morphisms tested on points; derived categories of coherent modules; dimension, depth and Cohen–Macaulay spaces | GL26 §2.2; GL26b §5; Lan26g §4; Lan26k §2, §3, §6 |
| `IntegralTransform/` | kernels, integral transforms, their functoriality in the kernel | GL26 §2.3, §2.5 |
| `CompleteIntersection/` | the operators of the conormal bundle of a regular embedding on Ext, finite generation of Ext over them, the characterization of local complete intersections by the growth of Hom and its derived invariance | Lan26l §§3–6 |
| `Duality/` | Grothendieck duality for algebraic spaces, the Tor-independence locus | GL26 §2.4 |
| `Perfectness/` | the pointwise characterization of perfect complexes, the perfect locus | GL26 §3 |
| `RelativelyPerfect/` | relatively perfect complexes | GL26 §4 |
| `RelativelyQuasiPerfect/` | relatively quasi-perfect complexes, $f^!$ and its base change | GL26 §5 |
| `BaseChange/` | properness and base change, bounded coherent preservation, base change for adjoints | GL26 §6, §9 |
| `Mates/` | base change morphisms in geometry | GL26 §7.2 |
| `Reflexivity/` | derived reflexivity | GL26 §8 |
| `Equivalence/` | full faithfulness and equivalences, descent and ascent along base change | GL26 §10 |
| `Invariance/` | Fourier–Mukai partnerships and what they preserve | GL26 Remarks 2.6, 2.7; GL26b, Lan26k (planned) |
| `Openness/` | openness and base change of the Fourier–Mukai loci | GL26 §12 |
| `PreferredEquivalence/` | preferred equivalence classes of t-structures on algebraic spaces | GL26 App. A |
| `WeakApproximability/` | weak approximability, its gluing along recollements, the case of algebraic spaces | LP26 |
| `SingularityCategory/` | singularity categories and germwise Fourier–Mukai loci (not yet created) | Lan26g (planned) |
| `Examples/` | the identity kernel, spherical twists, elliptic fibrations | GL26 §11; Seidel–Thomas |
| `Statements/` | the headline statements, gathered for the statement checks | GL26, LP26 |
| `Tags/` | the attribute `@[paper KEY "label"]` | — |

The tiers of the library, and what is checked in each, are in
[`results/VERIFICATION.md`](results/VERIFICATION.md).
