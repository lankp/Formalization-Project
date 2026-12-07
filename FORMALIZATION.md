# What is formalized

The preprints this project formalizes, the results of other works it formalizes on the way, and
where each subject lives in [`FourierMukai/`](FourierMukai/).  The TeX of each preprint, in the
authors' current version, is in [`manuscripts/`](manuscripts/); every source is registered in
[`sources.toml`](sources.toml).

## Preprints

| Key | Preprint | State |
|---|---|---|
| GL26 | Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for algebraic spaces*, [arXiv:2609.01298](https://arxiv.org/abs/2609.01298) | formalized |
| LP26 | Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*, [arXiv:2610.22161](https://arxiv.org/abs/2610.22161) | formalized |
| GL26b | Elías Guisado Villalgordo and Pat Lank, *Remarks on Fourier–Mukai invariances*, [arXiv:2611.21703](https://arxiv.org/abs/2611.21703) | planned |
| Lan26g | Pat Lank, *Germwise singular Fourier–Mukai partnerships*, [arXiv:2610.29944](https://arxiv.org/abs/2610.29944) | planned |
| Lan26k | Pat Lank, *Krull dimension is a Fourier–Mukai invariant*, [arXiv:2611.41136](https://arxiv.org/abs/2611.41136) | planned |
| Lan26l | Pat Lank, *Local complete intersections are derived invariant*, [arXiv:2612.01393](https://arxiv.org/abs/2612.01393) | planned |

**Formalized** means that every numbered result has a tagged declaration whose statement implies
the printed one (the questions the preprints raise aside), with no `sorry` and no axiom
beyond `propext`, `Classical.choice` and `Quot.sound`.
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

The results of other works that the proofs need and that Mathlib and AxiomMath lack (Neeman,
Lipman, Avramov–Iyengar–Lipman, Iyengar–Lipman–Neeman, Canonaco–Haesemeyer–Neeman–Stellari,
Seidel–Thomas, Kelly–Street, Kelly, Stacks Project tags) are listed with their declarations in
[`results/LITERATURE.md`](results/LITERATURE.md).  What AxiomMath provides for each Stacks tag
the preprints cite is in [`results/AXIOMMATH_TAGS.md`](results/AXIOMMATH_TAGS.md).

## Where the subjects are

One folder per subject, broadly in the order of GL26; the sources column names the sections of the
preprints a folder formalizes.

| Folder | Subject | Sources |
|---|---|---|
| `CategoricalPreliminaries/` | compact generation, thick subcategories, mates and their calculus, the 2-category of triangulated categories | GL26 §2.1, §7.1, App. B, App. C |
| `AlgebraicSpace/` | derived categories of algebraic spaces: affine and étale-local arguments, internal hom, supports, points | GL26 §2.2 |
| `IntegralTransform/` | kernels, integral transforms, their functoriality in the kernel | GL26 §2.3, §2.5 |
| `Duality/` | Grothendieck duality for algebraic spaces, the Tor-independence locus | GL26 §2.4 |
| `Perfectness/` | the pointwise characterization of perfect complexes, the perfect locus | GL26 §3 |
| `RelativelyPerfect/` | relatively perfect complexes | GL26 §4 |
| `RelativelyQuasiPerfect/` | relatively quasi-perfect complexes, $f^!$ and its base change | GL26 §5 |
| `BaseChange/` | properness and base change, bounded coherent preservation, base change for adjoints | GL26 §6, §9 |
| `Mates/` | base change morphisms in geometry | GL26 §7.2 |
| `Reflexivity/` | derived reflexivity | GL26 §8 |
| `Equivalence/` | full faithfulness and equivalences, descent and ascent along base change | GL26 §10 |
| `Invariance/` | Fourier–Mukai partnerships and what they preserve | GL26 Remarks 2.6, 2.7; GL26b, Lan26k, Lan26l (planned) |
| `Openness/` | openness and base change of the Fourier–Mukai loci | GL26 §12 |
| `PreferredEquivalence/` | preferred equivalence classes of t-structures on algebraic spaces | GL26 App. A |
| `WeakApproximability/` | weak approximability, its gluing along recollements, the case of algebraic spaces | LP26 |
| `SingularityCategory/` | singularity categories and germwise Fourier–Mukai loci (not yet created) | Lan26g (planned) |
| `Examples/` | the identity kernel, spherical twists, elliptic fibrations | GL26 §11; Seidel–Thomas |
| `Statements/` | the headline statements, gathered for the statement checks | GL26, LP26 |
| `Scheme/` | an older layer on Mathlib's schemes, which the library is replacing | — |
| `Tags/` | the attribute `@[paper KEY "label"]` | — |

## The three libraries

The folders are shared by three root files, by what a module imports:

- [`FourierMukai.lean`](FourierMukai.lean): the modules on Mathlib alone (`lake build`);
- [`FourierMukaiSpaces.lean`](FourierMukaiSpaces.lean): the modules on AxiomMath's algebraic
  spaces, about 6 700 AxiomMath modules (`lake build FourierMukaiSpaces`); an AxiomMath theorem
  beyond those is a hypothesis of the module that uses it, in a file `…Inputs.lean`;
- [`FourierMukaiFull.lean`](FourierMukaiFull.lean): the whole library, with the `…Discharge.lean`
  modules that prove those hypotheses from AxiomMath (`lake build FourierMukaiFull`, about
  19 000 AxiomMath modules).

The results of the preprints are stated without hypotheses of this kind in `FourierMukaiFull`.
