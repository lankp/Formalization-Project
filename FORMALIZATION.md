# What is formalized

## Preprints

| Key | Preprint | State |
|---|---|---|
| GL26 | Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for algebraic spaces*, [arXiv:2609.01298](https://arxiv.org/abs/2609.01298) | formalized, except Remark C.5; [main theorems](results/main-theorems/GL26.md) |
| LP26 | Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*, [arXiv:2610.22161](https://arxiv.org/abs/2610.22161) | formalized; [main theorems](results/main-theorems/LP26.md) |
| GL26b | Elías Guisado Villalgordo and Pat Lank, *Remarks on Fourier–Mukai invariances*, [arXiv:2611.21703](https://arxiv.org/abs/2611.21703) | formalized; [main theorems](results/main-theorems/GL26b.md) |
| Lan26g | Pat Lank, *Germwise singular Fourier–Mukai partnerships*, [arXiv:2610.29944](https://arxiv.org/abs/2610.29944) | formalized; [main theorems](results/main-theorems/Lan26g.md) |
| Lan26k | Pat Lank, *Krull dimension is a Fourier–Mukai invariant*, [arXiv:2611.41136](https://arxiv.org/abs/2611.41136) | formalized; [main theorems](results/main-theorems/Lan26k.md) |
| Lan26l | Pat Lank, *Local complete intersections are derived invariant*, [arXiv:2612.01393](https://arxiv.org/abs/2612.01393) | formalized; [main theorems](results/main-theorems/Lan26l.md) |
| Lan26m | Pat Lank, *Bondal–Orlov localization for klt type singularities*, [arXiv:2612.37725](https://arxiv.org/abs/2612.37725) | in progress; formalized: Theorem 1.4 (= Theorem A.5) with what it rests on, Lemma 8.4, Corollary A.7; open: the other results, see [`results/TODO.md`](results/TODO.md); [main theorems](results/main-theorems/Lan26m.md) |
| GVLMRP25 | Elías Guisado Villalgordo, Pat Lank, Kabeer Manali Rahul and Nebojsa Pavic, *Fiberwise criteria for Fourier–Mukai equivalences*, [arXiv:2512.16503](https://arxiv.org/abs/2512.16503) | cited by the others; the two results they need are proved |

**Formalized** means: every numbered result is proved, by a Lean theorem that carries its label and whose
statement implies the printed one.  Left out are the statements on enhancements in [GL26, Remark C.5], which
need stable ∞-categories, remarks with nothing to state, and open questions.
[`results/COVERAGE.md`](results/COVERAGE.md) lists each result; [`results/TODO.md`](results/TODO.md) lists
what is open.

[`results/LITERATURE.md`](results/LITERATURE.md) lists the results of other works that are proved here;
[`results/AXIOMMATH_TAGS.md`](results/AXIOMMATH_TAGS.md) lists what AxiomMath provides.

## Table of contents

The planned order of the library, after the
[Stacks Project](https://stacks.math.columbia.edu/browse).  After version 2 the code moves to `library/`,
with a folder for each part and a subfolder for each chapter.

| # | Part | Contents |
|---|---|---|
| 1 | `Preliminaries/` | categories, sites, commutative and homological algebra, modules and cohomology on sites |
| 2 | `SchemeTheory/` | schemes and topics in scheme theory |
| 3 | `AlgebraicSpaceTheory/` | algebraic spaces and topics in their geometry |
| 4 | `TriangulatedCategories/` | generation, the 2-category of triangulated categories, weak approximability |
| 5 | `DerivedCategoriesInGeometry/` | derived categories, duality, weak approximability: `Scheme/`, `AlgebraicSpace/` |
| 6 | `TopicsForDerivedCategoriesInGeometry/` | the subjects of the preprints: `FourierMukaiTheory/`, `SingularityTheory/` and others |

Hodge theory and K-theory join part 6 with the manuscripts that need them; deformation theory, stacks and
moduli enter only if a manuscript needs them.

## Where the subjects are

Today each subject is a folder of [`FourierMukai/`](FourierMukai/).

| Folder | Subject | Sources |
|---|---|---|
| `CategoricalPreliminaries/` | compact generation, thick subcategories, mates, the 2-category of triangulated categories | GL26 §2.1, §7.1, App. B, App. C |
| `AlgebraicSpace/` | derived categories of algebraic spaces, supports, points, coherent modules, germs, the regular locus, dimension and depth | GL26 §2.2, §3, App. A; GL26b §3, §5; Lan26g §3–§5, §8; Lan26k §2–§4, §6 |
| `IntegralTransform/` | kernels, integral transforms, equivalences of projective schemes | GL26 §2.3, §2.5, App. C |
| `CompleteIntersection/` | operators of a regular embedding on Ext, growth of Ext, derived invariance of local complete intersections | Lan26l §1, §3–§6 |
| `Duality/` | Grothendieck duality, the Tor-independence locus, relative Serre functors | GL26 §2.4; GL26b §3, §4; Lan26k §2 |
| `Perfectness/` | perfect complexes, the perfect locus, classical generators | GL26 §2.1, §3, §6; GL26b §2, §5; Lan26g §3, §4 |
| `RelativelyPerfect/` | relatively perfect complexes | GL26 §4, §5; Lan26g §5 |
| `RelativelyQuasiPerfect/` | relatively quasi-perfect complexes, $f^!$ and its base change | GL26 §5 |
| `BaseChange/` | properness and base change, bounded coherent preservation, base change for adjoints | GL26 §6, §9, §10 |
| `Mates/` | base change morphisms in geometry | GL26 §7.2 |
| `Reflexivity/` | derived reflexivity | GL26 §8 |
| `Equivalence/` | full faithfulness and equivalences, descent and ascent along base change | GL26 §10 |
| `Invariance/` | what Fourier–Mukai partners share: smoothness, Gorensteinness, dimension, depth, Cohen–Macaulayness | GL26 Remarks 2.6, 2.7; GL26b §1, §4, §5; Lan26k §1, §5, §6 |
| `Openness/` | openness and base change of the Fourier–Mukai loci | GL26 §12 |
| `PreferredEquivalence/` | preferred equivalence classes of t-structures on algebraic spaces | GL26 App. A |
| `WeakApproximability/` | weak approximability, its gluing along recollements, the case of algebraic spaces | LP26 |
| `SingularityCategory/` | singularity categories, germwise Fourier–Mukai loci, the ideal sheaf of the diagonal | Lan26g §1, §4–§8 |
| `Examples/` | spherical twists, elliptic fibrations, Poincaré bundles, projective bundles, inseparable curves, a conic bundle | GL26 §11; GL26b Example 1.2; Lan26g §1, §5, §8; Lan26k Example 5.3; Seidel–Thomas |
| `ForMathlib/`, `ForStacks/` | general results that extend Mathlib and AxiomMath | Lan26g §3, §4, §8; Lan26k §3, §6; Lan26l §2, §5; [`results/LITERATURE.md`](results/LITERATURE.md) |
| `Statements/` | the headline statements, gathered for the statement checks | GL26, LP26 |
| `Tags/` | the attribute `@[paper KEY "label"]` | — |
