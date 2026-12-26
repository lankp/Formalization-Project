# What is formalized

The preprints this project formalizes, the results of other works it formalizes on the way, and
where each subject lives in [`FourierMukai/`](FourierMukai/).  The TeX of each preprint, in the
authors' current version, is in [`manuscripts/`](manuscripts/); every source is registered in
[`sources.toml`](sources.toml).

## Preprints

| Key | Preprint | State |
|---|---|---|
| GL26 | Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for algebraic spaces*, [arXiv:2609.01298](https://arxiv.org/abs/2609.01298) | formalized, except one claim of Remark C.5 ([`results/TODO.md`](results/TODO.md)); [main theorems](results/main-theorems/GL26.md) |
| LP26 | Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*, [arXiv:2610.22161](https://arxiv.org/abs/2610.22161) | formalized; [main theorems](results/main-theorems/LP26.md) |
| GL26b | Elías Guisado Villalgordo and Pat Lank, *Remarks on Fourier–Mukai invariances*, [arXiv:2611.21703](https://arxiv.org/abs/2611.21703) | formalized; [main theorems](results/main-theorems/GL26b.md) |
| Lan26g | Pat Lank, *Germwise singular Fourier–Mukai partnerships*, [arXiv:2610.29944](https://arxiv.org/abs/2610.29944) | formalized; [main theorems](results/main-theorems/Lan26g.md) |
| Lan26k | Pat Lank, *Krull dimension is a Fourier–Mukai invariant*, [arXiv:2611.41136](https://arxiv.org/abs/2611.41136) | formalized; [main theorems](results/main-theorems/Lan26k.md) |
| Lan26l | Pat Lank, *Local complete intersections are derived invariant*, [arXiv:2612.01393](https://arxiv.org/abs/2612.01393) | formalized; [main theorems](results/main-theorems/Lan26l.md) |
| GVLMRP25 | Elías Guisado Villalgordo, Pat Lank, Kabeer Manali Rahul and Nebojsa Pavic, *Fiberwise criteria for Fourier–Mukai equivalences*, [arXiv:2512.16503](https://arxiv.org/abs/2512.16503) | cited by the others; the two results they need are proved, and its text is here so that citations are read from it |

**Formalized** means that every numbered result is proved by a theorem of the library, marked with the
label of the result (`@[paper GL26 "thm:fm_locus"]`), whose statement implies the printed one, with
no `sorry` and no axiom beyond `propext`, `Classical.choice` and `Quot.sound`.  Left out are one claim
of [GL26, Remark C.5], the remarks with nothing to state (commentary, citations, announcements;
status **N** in `results/COVERAGE.md`) and the open questions the preprints raise.

The statements themselves, without proofs, are in [`Preprints/`](Preprints/);
[`README.md`](README.md), "How to check this formalization", says how to read them, and
[`results/main-theorems/`](results/main-theorems/README.md) sets the theorems of each introduction, as
printed, beside the Lean statement.
[`results/COVERAGE.md`](results/COVERAGE.md) lists each result with its theorem;
[`results/TODO.md`](results/TODO.md) lists the claims and generalizations that are open.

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
| `AlgebraicSpace/` | derived categories of algebraic spaces: affine and étale-local arguments, internal hom, supports, points; coherent modules; localization at a germ; smooth morphisms tested on points; the regular locus and quasi-excellent spaces; dimension, depth, Cohen–Macaulay spaces, connected components | GL26 §2.2, §3, App. A; GL26b §3, §5; Lan26g §3–§5, §8; Lan26k §2–§4, §6 |
| `IntegralTransform/` | kernels, integral transforms, their functoriality in the kernel, equivalences of projective schemes | GL26 §2.3, §2.5, App. C |
| `CompleteIntersection/` | the operators of the conormal bundle of a regular embedding on Ext, finite generation of Ext over them, their global form, the growth of Ext, derived invariance of local complete intersections | Lan26l §1, §3–§6 |
| `Duality/` | Grothendieck duality for algebraic spaces, the Tor-independence locus, relative Serre functors, duality over a field | GL26 §2.4; GL26b §3, §4; Lan26k §2 |
| `Perfectness/` | the pointwise characterization of perfect complexes, the perfect locus, perfect complexes on regular spaces, classical generators | GL26 §2.1, §3, §6; GL26b §2, §5; Lan26g §3, §4 |
| `RelativelyPerfect/` | relatively perfect complexes | GL26 §4, §5; Lan26g §5 |
| `RelativelyQuasiPerfect/` | relatively quasi-perfect complexes, $f^!$ and its base change | GL26 §5 |
| `BaseChange/` | properness and base change, bounded coherent preservation, base change for adjoints | GL26 §6, §9, §10 |
| `Mates/` | base change morphisms in geometry | GL26 §7.2 |
| `Reflexivity/` | derived reflexivity | GL26 §8 |
| `Equivalence/` | full faithfulness and equivalences, descent and ascent along base change | GL26 §10 |
| `Invariance/` | Fourier–Mukai partnerships and what they preserve: smoothness, Gorensteinness, dimension, depth, Cohen–Macaulayness | GL26 Remarks 2.6, 2.7; GL26b §1, §4, §5; Lan26k §1, §5, §6 |
| `Openness/` | openness and base change of the Fourier–Mukai loci | GL26 §12 |
| `PreferredEquivalence/` | preferred equivalence classes of t-structures on algebraic spaces | GL26 App. A |
| `WeakApproximability/` | weak approximability, its gluing along recollements, the case of algebraic spaces | LP26 |
| `SingularityCategory/` | singularity categories, germwise Fourier–Mukai loci, the ideal sheaf of the diagonal | Lan26g §1, §4–§8 |
| `Examples/` | the identity kernel, spherical twists, elliptic fibrations, Poincaré bundles, projective bundles, inseparable curves, an arithmetic conic bundle | GL26 §11; GL26b Example 1.2; Lan26g §1, §5, §8; Lan26k Example 5.3; Seidel–Thomas |
| `ForMathlib/`, `ForStacks/` | general results at Mathlib's and AxiomMath's paths, among them the local algebra of complete intersections | Lan26g §3, §4, §8; Lan26k §3, §6; Lan26l §2, §5; [`results/LITERATURE.md`](results/LITERATURE.md) |
| `Statements/` | the headline statements, gathered for the statement checks | GL26, LP26 |
| `Tags/` | the attribute `@[paper KEY "label"]` | — |

The tiers of the library, and what is checked in each, are in
[`results/VERIFICATION.md`](results/VERIFICATION.md).
