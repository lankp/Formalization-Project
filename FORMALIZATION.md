# What is formalized

## Preprints

| Key | Preprint | State |
|---|---|---|
| GL26 | Elías Guisado Villalgordo and Pat Lank, *Relative Fourier–Mukai theory for algebraic spaces*, [arXiv:2609.01298](https://arxiv.org/abs/2609.01298) | formalized, except Remark C.5 |
| LP26 | Pat Lank and Bregje Pauwels, *Gluing weak approximability along recollements*, [arXiv:2610.22161](https://arxiv.org/abs/2610.22161) | formalized |
| GL26b | Elías Guisado Villalgordo and Pat Lank, *Remarks on Fourier–Mukai invariances*, [arXiv:2611.21703](https://arxiv.org/abs/2611.21703) | formalized |
| Lan26g | Pat Lank, *Germwise singular Fourier–Mukai partnerships*, [arXiv:2610.29944](https://arxiv.org/abs/2610.29944) | formalized |
| Lan26k | Pat Lank, *Krull dimension is a Fourier–Mukai invariant*, [arXiv:2611.41136](https://arxiv.org/abs/2611.41136) | formalized |
| Lan26l | Pat Lank, *Local complete intersections are derived invariant*, [arXiv:2612.01393](https://arxiv.org/abs/2612.01393) | formalized |
| Lan26m | Pat Lank, *Bondal–Orlov localization for klt type singularities*, [arXiv:2612.37725](https://arxiv.org/abs/2612.37725) | in progress: formalized, except what needs resolution of singularities, vanishing theorems or the minimal model program |
| Lan26n | Pat Lank, *Arithmetic toricness is a Fourier–Mukai invariant*, arXiv: forthcoming | formalized |
| GVLMRP25 | Elías Guisado Villalgordo, Pat Lank, Kabeer Manali Rahul and Nebojsa Pavic, *Fiberwise criteria for Fourier–Mukai equivalences*, [arXiv:2512.16503](https://arxiv.org/abs/2512.16503) | cited by the others; the two results they need are proved |

**Formalized**: every numbered result is proved by a Lean theorem that carries its label and implies it.
[`results/COVERAGE.md`](results/COVERAGE.md) lists each result, [`results/TODO.md`](results/TODO.md) what is
open, [`results/LITERATURE.md`](results/LITERATURE.md) what is proved of other works.

## Table of contents

The library is the folder [`library/`](library/), ordered as the
[Stacks Project](https://stacks.math.columbia.edu/browse): a part is a folder, a chapter a folder in it, with its number
there.  The subjects of the preprints have folders of their own, without a number.  Hodge theory and K-theory are
added with the manuscripts that need them.

| # | Part | Files | What is in it |
|---|---|---|---|
| 1 | [Preliminaries](library/Preliminaries/) | 5572 | General results on categories, rings, complexes, derived categories and sheaves on sites |
| 2 | [Scheme theory](library/SchemeTheory/) | 5092 | Schemes, their modules and their cohomology |
| 3 | [Algebraic space theory](library/AlgebraicSpaceTheory/) | 2676 | Algebraic spaces, their points, morphisms, modules and cohomology |
| 4 | [Triangulated categories](library/TriangulatedCategories/) | 138 | Triangulated categories in the preprints: generation, the 2-category, abstract weak approximability |
| 5 | [Derived categories in geometry](library/DerivedCategoriesInGeometry/) | 1928 | Derived categories and duality for schemes and for algebraic spaces, with weak approximability |
| 6 | [Topics for derived categories in geometry](library/TopicsForDerivedCategoriesInGeometry/) | 862 | The subjects of the preprints |
| | all | 16268 | |

### 1. Preliminaries

| Folder | Chapter | Files | Contents |
|---|---|---|---|
| [`SetTheory/`](library/Preliminaries/SetTheory/) | 3 | 20 | bounded categories of schemes, cardinal bounds |
| [`Categories/`](library/Preliminaries/Categories/) | 4 | 316 | adjunctions and mates, bicategories, functors, limits, monoidal categories, full subcategories |
| [`Topology/`](library/Preliminaries/Topology/) | 5 | 79 | closed and generic points, irreducible components |
| [`SheavesOnSpaces/`](library/Preliminaries/SheavesOnSpaces/) | 6 | 80 | stalks, pushforward and pullback, sheaves of rings and of modules |
| [`SitesAndSheaves/`](library/Preliminaries/SitesAndSheaves/) | 7 | 131 | sites, sheafification, morphisms of sites and topoi, localization, points |
| [`Stacks/`](library/Preliminaries/Stacks/) | 8 | 6 | descent data and stacks over a site |
| [`Fields/`](library/Preliminaries/Fields/) | 9 | 9 | Kummer extensions |
| [`CommutativeAlgebra/`](library/Preliminaries/CommutativeAlgebra/) | 10 | 902 | rings and modules, base change, linear algebra, regular sequences and regular local rings, polynomial growth |
| [`HomologicalAlgebra/`](library/Preliminaries/HomologicalAlgebra/) | 12 | 95 | additive categories, complexes, exact sequences, projective resolutions, spectral sequences |
| [`DerivedCategories/`](library/Preliminaries/DerivedCategories/) | 13 | 457 | shifts, triangles, homotopy categories, derived categories and functors, derived categories of modules over a ring |
| [`SimplicialMethods/`](library/Preliminaries/SimplicialMethods/) | 14 | 4 | simplicial objects |
| [`MoreOnAlgebra/`](library/Preliminaries/MoreOnAlgebra/) | 15 | 801 | derived tensor products, Ext and Tor over rings, Koszul and perfect complexes, projective dimension, minimal resolutions |
| [`SheavesOfModules/`](library/Preliminaries/SheavesOfModules/) | 17 | 283 | quasi-coherent, coherent, flat and locally free sheaves of modules; tensor product and sheaf hom |
| [`ModulesOnSites/`](library/Preliminaries/ModulesOnSites/) | 18 | 676 | graded sheaves of modules and algebras, doubled degrees |
| [`Injectives/`](library/Preliminaries/Injectives/) | 19 | 24 | enough injectives, Grothendieck abelian categories |
| [`CohomologyOfSheaves/`](library/Preliminaries/CohomologyOfSheaves/) | 20 | 609 | morphisms from the cohomology of the derived sheaf hom |
| [`CohomologyOnSites/`](library/Preliminaries/CohomologyOnSites/) | 21 | 668 | derived tensor product and sheaf hom on a ringed site, right derived sections |
| [`DifferentialGradedAlgebra/`](library/Preliminaries/DifferentialGradedAlgebra/) | 22 | 218 | differential graded algebras and modules: bar construction, semi-free modules, tensor products |
| [`DividedPowerAlgebra/`](library/Preliminaries/DividedPowerAlgebra/) | 23 | 162 | divided powers, Tate resolutions, Γ-derivations, acyclic closures |
| [`DifferentialGradedSheaves/`](library/Preliminaries/DifferentialGradedSheaves/) | 24 | 18 | sheaves of differential graded algebras and modules |
| [`Hypercoverings/`](library/Preliminaries/Hypercoverings/) | 25 | 1 | hypercoverings |
| [`Combinatorics/`](library/Preliminaries/Combinatorics/) |  | 5 | tuples, finite products and supports, binomial coefficients, choices by well-founded recursion |
| [`ConvexGeometry/`](library/Preliminaries/ConvexGeometry/) |  | 5 | cones and their faces, the double description of a cone, finite unions |
| [`Tags/`](library/Preliminaries/Tags/) |  | 3 | the attribute `@[paper KEY "label"]` that marks the results of the preprints |

### 2. Scheme theory

| Folder | Chapter | Files | Contents |
|---|---|---|---|
| [`Schemes/`](library/SchemeTheory/Schemes/) | 26 | 188 | fibres, affine charts, residue fields, algebras of sections, modules on a scheme and their stalks |
| [`ConstructionsOfSchemes/`](library/SchemeTheory/ConstructionsOfSchemes/) | 27 | 687 | the relative `Proj` and its twists, projective bundles, projective space |
| [`PropertiesOfSchemes/`](library/SchemeTheory/PropertiesOfSchemes/) | 28 | 361 | Noetherian schemes, regularity, flat morphisms and dimension |
| [`MorphismsOfSchemes/`](library/SchemeTheory/MorphismsOfSchemes/) | 29 | 591 | birational morphisms, normalization, cyclic covers, quasi-excellence, local complete intersections |
| [`CohomologyOfSchemes/`](library/SchemeTheory/CohomologyOfSchemes/) | 30 | 423 | vanishing above the dimension, growth of the cohomology of twists, high twists, the Leray spectral sequence |
| [`Divisors/`](library/SchemeTheory/Divisors/) | 31 | 573 | Cartier and Weil divisors, divisors with rational coefficients, ramification, normal crossings, meromorphic sections, zero schemes |
| [`LimitsOfSchemes/`](library/SchemeTheory/LimitsOfSchemes/) | 32 | 214 | limits of affine schemes |
| [`Varieties/`](library/SchemeTheory/Varieties/) | 33 | 316 | schemes over a field: Cohen–Macaulay points, global sections, geometric regularity |
| [`TopologiesOnSchemes/`](library/SchemeTheory/TopologiesOnSchemes/) | 34 | 127 | affine objects and residue fields in the big fppf site |
| [`Descent/`](library/SchemeTheory/Descent/) | 35 | 359 | descent of quasi-coherent sheaves, of properties and of schemes along flat covers |
| [`MoreOnMorphisms/`](library/SchemeTheory/MoreOnMorphisms/) | 37 | 300 | étale coverings and finite locally free coverings |
| [`MoreOnFlatness/`](library/SchemeTheory/MoreOnFlatness/) | 38 | 204 | flattening, purity, generic flatness |
| [`GroupoidSchemes/`](library/SchemeTheory/GroupoidSchemes/) | 39 | 139 | abelian varieties of dimension one, the Poincaré sheaf |
| [`MoreOnGroupoidSchemes/`](library/SchemeTheory/MoreOnGroupoidSchemes/) | 40 | 32 | slicing and étale localization of groupoid schemes |
| [`EtaleMorphismsOfSchemes/`](library/SchemeTheory/EtaleMorphismsOfSchemes/) | 41 | 25 | unramified and étale morphisms, their functorial properties |
| [`ChowHomologyAndChernClasses/`](library/SchemeTheory/ChowHomologyAndChernClasses/) | 42 | 91 | cycles, lengths, rational equivalence, Chern classes |
| [`IntersectionTheory/`](library/SchemeTheory/IntersectionTheory/) | 43 | 2 | intersection multiplicities |
| [`PicardSchemesOfCurves/`](library/SchemeTheory/PicardSchemesOfCurves/) | 44 | 106 | the Picard functor of a curve, relative effective divisors |
| [`WeilCohomologyTheories/`](library/SchemeTheory/WeilCohomologyTheories/) | 45 | 3 | what the cycle classes use |
| [`AdequateModules/`](library/SchemeTheory/AdequateModules/) | 46 | 1 | adequate modules |
| [`DiscriminantsAndDifferents/`](library/SchemeTheory/DiscriminantsAndDifferents/) | 49 | 26 | the different, the trace and the canonical module of a quasi-finite morphism |
| [`DeRhamCohomology/`](library/SchemeTheory/DeRhamCohomology/) | 50 | 18 | the de Rham complex |
| [`LocalCohomology/`](library/SchemeTheory/LocalCohomology/) | 51 | 9 | cohomology with support, depth |
| [`AlgebraicAndFormalGeometry/`](library/SchemeTheory/AlgebraicAndFormalGeometry/) | 52 | 44 | formal functions, algebraization of formal sheaves |
| [`AlgebraicCurves/`](library/SchemeTheory/AlgebraicCurves/) | 53 | 65 | plane cubics, conics, regular curves that are not smooth, proper flat models |
| [`ResolutionOfSurfaces/`](library/SchemeTheory/ResolutionOfSurfaces/) | 54 | 7 | dominating blowups, rational singularities |
| [`SemistableReduction/`](library/SchemeTheory/SemistableReduction/) | 55 | 2 | models of curves |
| [`FunctorsAndMorphisms/`](library/SchemeTheory/FunctorsAndMorphisms/) | 56 | 12 | functors between categories of quasi-coherent sheaves |
| [`FundamentalGroupsOfSchemes/`](library/SchemeTheory/FundamentalGroupsOfSchemes/) | 58 | 1 | finite étale covers |
| [`EtaleCohomology/`](library/SchemeTheory/EtaleCohomology/) | 59 | 85 | the étale site, its points, étale cohomology and quasi-coherent sheaves |
| [`ProEtaleCohomology/`](library/SchemeTheory/ProEtaleCohomology/) | 61 | 7 | weakly étale maps, w-local rings |
| [`RelativeCycles/`](library/SchemeTheory/RelativeCycles/) | 62 | 4 | specialization of cycles |
| [`ToricSchemes/`](library/SchemeTheory/ToricSchemes/) |  | 70 | fans, their refinements and the toric schemes of fans |

### 3. Algebraic space theory

| Folder | Chapter | Files | Contents |
|---|---|---|---|
| [`AlgebraicSpaces/`](library/AlgebraicSpaceTheory/AlgebraicSpaces/) | 65 | 153 | the definitions that the preprints use, fibre products of the big site |
| [`PropertiesOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/) | 66 | 871 | étale charts, points, dimension, regularity, quasi-excellence, Cohen–Macaulay spaces, modules |
| [`MorphismsOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/) | 67 | 395 | quasi-affine and smooth morphisms, closed subspaces, faithfully flat morphisms |
| [`DecentAlgebraicSpaces/`](library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/) | 68 | 133 | closed points, residual spaces |
| [`CohomologyOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/CohomologyOfAlgebraicSpaces/) | 69 | 266 | higher direct images, countably generated modules, sections of filtered colimits |
| [`LimitsOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/) | 70 | 246 | modules of finite type, embeddings into spectra of symmetric algebras |
| [`DivisorsOnAlgebraicSpaces/`](library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/) | 71 | 149 | projective bundles, projective morphisms over an affine base |
| [`AlgebraicSpacesOverFields/`](library/AlgebraicSpaceTheory/AlgebraicSpacesOverFields/) | 72 | 25 | integral and proper spaces, field extensions, the Euler characteristic |
| [`TopologiesOnAlgebraicSpaces/`](library/AlgebraicSpaceTheory/TopologiesOnAlgebraicSpaces/) | 73 | 15 | étale, fppf and fpqc coverings of algebraic spaces |
| [`DescentAndAlgebraicSpaces/`](library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/) | 74 | 95 | disjoint unions of open subspaces |
| [`MoreOnMorphismsOfSpaces/`](library/AlgebraicSpaceTheory/MoreOnMorphismsOfSpaces/) | 76 | 125 | Gorenstein morphisms, thickenings |
| [`FlatnessOnAlgebraicSpaces/`](library/AlgebraicSpaceTheory/FlatnessOnAlgebraicSpaces/) | 77 | 19 | flat locus, universal flatness and purity on algebraic spaces |
| [`GroupoidsInAlgebraicSpaces/`](library/AlgebraicSpaceTheory/GroupoidsInAlgebraicSpaces/) | 78 | 19 | groupoids and equivalence relations in algebraic spaces, their quotients |
| [`MoreOnGroupoidsInSpaces/`](library/AlgebraicSpaceTheory/MoreOnGroupoidsInSpaces/) | 79 | 84 | finite and quasi-finite groupoids, slicing, étale localization |
| [`Bootstrap/`](library/AlgebraicSpaceTheory/Bootstrap/) | 80 | 12 | sheaves with a flat cover are algebraic spaces |
| [`PushoutsOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/PushoutsOfAlgebraicSpaces/) | 81 | 42 | pushouts, elementary distinguished squares, gluing along a closed subspace |
| [`ChowGroupsOfSpaces/`](library/AlgebraicSpaceTheory/ChowGroupsOfSpaces/) | 82 | 12 | cycles, flat pullback, proper pushforward |
| [`SimplicialSpaces/`](library/AlgebraicSpaceTheory/SimplicialSpaces/) | 85 | 2 | sheaves and cohomology on simplicial algebraic spaces |
| [`FormalAlgebraicSpaces/`](library/AlgebraicSpaceTheory/FormalAlgebraicSpaces/) | 87 | 6 | formal algebraic spaces and completions |
| [`AlgebraizationOfFormalSpaces/`](library/AlgebraicSpaceTheory/AlgebraizationOfFormalSpaces/) | 88 | 3 | formal modifications |
| [`ResolutionOfSurfacesRevisited/`](library/AlgebraicSpaceTheory/ResolutionOfSurfacesRevisited/) | 89 | 2 | modifications of two-dimensional spaces |
| [`ToricSpaces/`](library/AlgebraicSpaceTheory/ToricSpaces/) |  | 2 | toric schemes of fans as algebraic spaces |

### 4. Triangulated categories

| Folder | Chapter | Files | Contents |
|---|---|---|---|
| [`TriangulatedCategories/`](library/TriangulatedCategories/) itself |  | 20 | the definitions, functors, triangles, Postnikov systems |
| [`Generation/`](library/TriangulatedCategories/Generation/) |  | 21 | compact and classical generators, thick and localizing subcategories |
| [`Linear/`](library/TriangulatedCategories/Linear/) |  | 3 | growth of Hom groups, Serre duality |
| [`Mates/`](library/TriangulatedCategories/Mates/) |  | 20 | the calculus of mates for adjoint functors and pseudofunctors |
| [`OrthogonalDecomposition/`](library/TriangulatedCategories/OrthogonalDecomposition/) |  | 5 | orthogonal decompositions, indecomposable objects |
| [`PreferredEquivalence/`](library/TriangulatedCategories/PreferredEquivalence/) |  | 4 | the preferred equivalence class of t-structures |
| [`TStructure/`](library/TriangulatedCategories/TStructure/) |  | 3 | torsion modules, sums of cohomology objects |
| [`TwoCategory/`](library/TriangulatedCategories/TwoCategory/) |  | 5 | the 2-category of triangulated categories |
| [`VerdierLocalization/`](library/TriangulatedCategories/VerdierLocalization/) |  | 14 | Verdier quotients, adjoints of the inclusion of a kernel |
| [`WeakApproximability/`](library/TriangulatedCategories/WeakApproximability/) |  | 43 | recollements, glued t-structures, weak approximability and its gluing |

### 5. Derived categories in geometry

| Folder | Chapter | Files | Contents |
|---|---|---|---|
| [`Scheme/DerivedCategoriesOfSchemes/`](library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/) | 36 | 650 | derived direct and inverse images, derived global sections, supports, perfect complexes |
| [`Scheme/DualizingComplexes/`](library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/) | 47 | 138 | normalized dualizing complexes, the derived category with supports of a ring |
| [`Scheme/DualityForSchemes/`](library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/) | 48 | 397 | Gorenstein morphisms, dualizing complexes over a field, the adjoint triple |
| [`Scheme/DerivedCategoriesOfVarieties/`](library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfVarieties/) | 57 | 109 | Beilinson's resolution, resolutions of the diagonal, finiteness of morphisms, points of curves |
| [`Scheme/CanonicalDivisors/`](library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/) |  | 57 | canonical and crepant divisors, discrepancies, pairs |
| [`Scheme/WeakApproximability/`](library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/) |  | 7 | weak approximability of the derived category of a ring, with supports |
| [`AlgebraicSpace/DerivedCategoriesOfSpaces/`](library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/) | 75 | 519 | derived inverse and direct images, base change, internal Hom, mates, coherent complexes, supports |
| [`AlgebraicSpace/DualityForSpaces/`](library/DerivedCategoriesInGeometry/AlgebraicSpace/DualityForSpaces/) | 86 | 31 | dualizing complexes, trace maps |
| [`AlgebraicSpace/PreferredEquivalence/`](library/DerivedCategoriesInGeometry/AlgebraicSpace/PreferredEquivalence/) |  | 3 | the standard t-structure is in the preferred equivalence class |
| [`AlgebraicSpace/WeakApproximability/`](library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/) |  | 17 | weak approximability of the derived category of an algebraic space, with supports |

### 6. Topics for derived categories in geometry

| Folder | Chapter | Files | Contents |
|---|---|---|---|
| [`BaseChange/`](library/TopicsForDerivedCategoriesInGeometry/BaseChange/) |  | 31 | base change for adjoints, bounded coherent complexes, properness |
| [`DirectImageLocalization/`](library/TopicsForDerivedCategoriesInGeometry/DirectImageLocalization/) |  | 93 | the direct image as a localization of bounded coherent categories |
| [`Duality/`](library/TopicsForDerivedCategoriesInGeometry/Duality/) |  | 83 | Grothendieck duality, relative Serre functors, duality over a field |
| [`Perfectness/`](library/TopicsForDerivedCategoriesInGeometry/Perfectness/) |  | 47 | pointwise criteria for perfect complexes, the perfect locus, generators |
| [`Reflexivity/`](library/TopicsForDerivedCategoriesInGeometry/Reflexivity/) |  | 15 | derived reflexivity |
| [`RelativelyPerfect/`](library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/) |  | 16 | relatively perfect complexes |
| [`RelativelyQuasiPerfect/`](library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/) |  | 25 | relatively quasi-perfect complexes, the functor $f^!$ and its base change |
| [`FourierMukaiTheory/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/) itself |  | 2 | the main theorems of [GL26], gathered |
| [`FourierMukaiTheory/BaseChange/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/BaseChange/) |  | 18 | base change of integral transforms, adjoint kernels |
| [`FourierMukaiTheory/DeterminantalPartners/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/DeterminantalPartners/) |  | 11 | two surfaces that are partners, one normal and one not |
| [`FourierMukaiTheory/Equivalence/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Equivalence/) |  | 8 | full faithfulness and equivalences under base change |
| [`FourierMukaiTheory/Examples/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/) |  | 169 | identity kernels, spherical twists, elliptic fibrations, Poincaré bundles, projective bundles |
| [`FourierMukaiTheory/FieldKernels/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/FieldKernels/) |  | 52 | partners over a field: the support of the kernel, points sent to points, toric varieties |
| [`FourierMukaiTheory/IntegralTransform/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/IntegralTransform/) |  | 52 | kernels, integral transforms, convolution, linearity over the base |
| [`FourierMukaiTheory/Invariance/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/) |  | 31 | what Fourier–Mukai partners share: smoothness, Gorensteinness, dimension, depth |
| [`FourierMukaiTheory/Openness/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/) |  | 21 | openness and base change of the Fourier–Mukai loci |
| [`FourierMukaiTheory/ProjectiveSchemes/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/ProjectiveSchemes/) |  | 14 | equivalences of projective schemes are integral transforms |
| [`SingularityTheory/CompleteIntersection/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/CompleteIntersection/) |  | 94 | operators on Ext, finite generation, growth, derived invariance of local complete intersections |
| [`SingularityTheory/Examples/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/Examples/) |  | 21 | dual numbers, inseparable curves, an arithmetic conic bundle |
| [`SingularityTheory/LocalRings/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/LocalRings/) |  | 33 | Betti numbers, complexity and deviations of local rings, minimal acyclic closures |
| [`SingularityTheory/RationalSingularities/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/RationalSingularities/) |  | 2 | rational singularities |
| [`SingularityTheory/SingularityCategory/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/SingularityCategory/) |  | 24 | singularity categories, germwise Fourier–Mukai loci, the ideal sheaf of the diagonal |
