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
| Lan26m | Pat Lank, *Bondal–Orlov localization for klt type singularities*, [arXiv:2612.37725](https://arxiv.org/abs/2612.37725) | in progress: formalized, except what needs resolution of singularities, vanishing theorems or the minimal model program: [`results/TODO.md`](results/TODO.md) |
| GVLMRP25 | Elías Guisado Villalgordo, Pat Lank, Kabeer Manali Rahul and Nebojsa Pavic, *Fiberwise criteria for Fourier–Mukai equivalences*, [arXiv:2512.16503](https://arxiv.org/abs/2512.16503) | cited by the others; the two results they need are proved |

**Formalized**: every numbered result is proved by a Lean theorem that carries its label and implies it.
[`results/COVERAGE.md`](results/COVERAGE.md) lists each result, [`results/TODO.md`](results/TODO.md) what is
open, [`results/LITERATURE.md`](results/LITERATURE.md) what is proved of other works.

## Table of contents

The library is the folder [`library/`](library/).  Its structure follows the table of contents of the
[Stacks Project](https://stacks.math.columbia.edu/browse): a part is a folder, a chapter a folder in it, and the number
is that of the chapter in the Stacks Project.  The subjects of the preprints have folders of their own, without a
number.  Hodge theory and K-theory are added with the manuscripts that need them.

| # | Part | Our files | From AxiomMath | What is in it |
|---|---|---|---|---|
| 1 | [Preliminaries](library/Preliminaries/) | 498 | 4963 | General results on categories, rings, complexes, derived categories and sheaves on sites |
| 2 | [Scheme theory](library/SchemeTheory/) | 218 | 4530 | Schemes, their modules and their cohomology |
| 3 | [Algebraic space theory](library/AlgebraicSpaceTheory/) | 113 | 2542 | Algebraic spaces, their points, morphisms, modules and cohomology |
| 4 | [Triangulated categories](library/TriangulatedCategories/) | 133 | 0 | Triangulated categories in the preprints: generation, the 2-category, abstract weak approximability |
| 5 | [Derived categories in geometry](library/DerivedCategoriesInGeometry/) | 387 | 1331 | Derived categories and duality for schemes and for algebraic spaces, with weak approximability |
| 6 | [Topics for derived categories in geometry](library/TopicsForDerivedCategoriesInGeometry/) | 775 | 0 | The subjects of the preprints |
| | all | 2124 | 13366 | |

### 1. Preliminaries

| Folder | Chapter | Our files | From AxiomMath | Contents |
|---|---|---|---|---|
| [`SetTheory/`](library/Preliminaries/SetTheory/) | 3 | 0 | 20 | bounded categories of schemes, cardinal bounds |
| [`Categories/`](library/Preliminaries/Categories/) | 4 | 60 | 241 | adjunctions and mates, bicategories, functors, limits, monoidal categories, full subcategories |
| [`Topology/`](library/Preliminaries/Topology/) | 5 | 4 | 73 | closed and generic points, irreducible components |
| [`SheavesOnSpaces/`](library/Preliminaries/SheavesOnSpaces/) | 6 | 0 | 78 | stalks, pushforward and pullback, sheaves of rings and of modules |
| [`SitesAndSheaves/`](library/Preliminaries/SitesAndSheaves/) | 7 | 0 | 131 | sites, sheafification, morphisms of sites and topoi, localization, points |
| [`Stacks/`](library/Preliminaries/Stacks/) | 8 | 0 | 6 | descent data and stacks over a site |
| [`Fields/`](library/Preliminaries/Fields/) | 9 | 3 | 6 | Kummer extensions |
| [`CommutativeAlgebra/`](library/Preliminaries/CommutativeAlgebra/) | 10 | 106 | 746 | rings and modules, base change, linear algebra, regular sequences and regular local rings, polynomial growth |
| [`HomologicalAlgebra/`](library/Preliminaries/HomologicalAlgebra/) | 12 | 33 | 61 | additive categories, complexes, exact sequences, projective resolutions, spectral sequences |
| [`DerivedCategories/`](library/Preliminaries/DerivedCategories/) | 13 | 101 | 342 | shifts, triangles, homotopy categories, derived categories and functors, derived categories of modules over a ring |
| [`SimplicialMethods/`](library/Preliminaries/SimplicialMethods/) | 14 | 0 | 4 | simplicial objects |
| [`MoreOnAlgebra/`](library/Preliminaries/MoreOnAlgebra/) | 15 | 67 | 727 | derived tensor products, Ext and Tor over rings, Koszul and perfect complexes, projective dimension, minimal resolutions |
| [`SheavesOfModules/`](library/Preliminaries/SheavesOfModules/) | 17 | 0 | 279 | quasi-coherent, coherent, flat and locally free sheaves of modules; tensor product and sheaf hom |
| [`ModulesOnSites/`](library/Preliminaries/ModulesOnSites/) | 18 | 11 | 655 | graded sheaves of modules and algebras, doubled degrees |
| [`Injectives/`](library/Preliminaries/Injectives/) | 19 | 0 | 24 | enough injectives, Grothendieck abelian categories |
| [`CohomologyOfSheaves/`](library/Preliminaries/CohomologyOfSheaves/) | 20 | 1 | 600 | morphisms from the cohomology of the derived sheaf hom |
| [`CohomologyOnSites/`](library/Preliminaries/CohomologyOnSites/) | 21 | 6 | 668 | derived tensor product and sheaf hom on a ringed site, right derived sections |
| [`DifferentialGradedAlgebra/`](library/Preliminaries/DifferentialGradedAlgebra/) | 22 | 20 | 198 | differential graded algebras and modules: bar construction, semi-free modules, tensor products |
| [`DividedPowerAlgebra/`](library/Preliminaries/DividedPowerAlgebra/) | 23 | 77 | 83 | divided powers, Tate resolutions, Γ-derivations, acyclic closures |
| [`DifferentialGradedSheaves/`](library/Preliminaries/DifferentialGradedSheaves/) | 24 | 0 | 18 | sheaves of differential graded algebras and modules |
| [`Hypercoverings/`](library/Preliminaries/Hypercoverings/) | 25 | 0 | 1 | hypercoverings |
| [`Combinatorics/`](library/Preliminaries/Combinatorics/) |  | 5 | 0 | tuples, finite products and supports, binomial coefficients, choices by well-founded recursion |
| [`ConvexGeometry/`](library/Preliminaries/ConvexGeometry/) |  | 3 | 0 | cones and their faces, the double description of a cone, finite unions |
| [`Tags/`](library/Preliminaries/Tags/) |  | 1 | 2 | the attribute `@[paper KEY "label"]` that marks the results of the preprints |

### 2. Scheme theory

| Folder | Chapter | Our files | From AxiomMath | Contents |
|---|---|---|---|---|
| [`Schemes/`](library/SchemeTheory/Schemes/) | 26 | 41 | 118 | fibres, affine charts, residue fields, algebras of sections, modules on a scheme and their stalks |
| [`ConstructionsOfSchemes/`](library/SchemeTheory/ConstructionsOfSchemes/) | 27 | 14 | 634 | the relative `Proj` and its twists, projective bundles, projective space |
| [`PropertiesOfSchemes/`](library/SchemeTheory/PropertiesOfSchemes/) | 28 | 11 | 336 | Noetherian schemes, regularity, flat morphisms and dimension |
| [`MorphismsOfSchemes/`](library/SchemeTheory/MorphismsOfSchemes/) | 29 | 38 | 499 | birational morphisms, normalization, cyclic covers, quasi-excellence, local complete intersections |
| [`CohomologyOfSchemes/`](library/SchemeTheory/CohomologyOfSchemes/) | 30 | 7 | 403 | vanishing above the dimension, growth of the cohomology of twists, high twists, the Leray spectral sequence |
| [`Divisors/`](library/SchemeTheory/Divisors/) | 31 | 74 | 452 | Cartier and Weil divisors, divisors with rational coefficients, ramification, normal crossings, meromorphic sections, zero schemes |
| [`LimitsOfSchemes/`](library/SchemeTheory/LimitsOfSchemes/) | 32 | 1 | 212 | limits of affine schemes |
| [`Varieties/`](library/SchemeTheory/Varieties/) | 33 | 8 | 264 | schemes over a field: Cohen–Macaulay points, global sections, geometric regularity |
| [`TopologiesOnSchemes/`](library/SchemeTheory/TopologiesOnSchemes/) | 34 | 3 | 123 | affine objects and residue fields in the big fppf site |
| [`Descent/`](library/SchemeTheory/Descent/) | 35 | 0 | 356 | descent of quasi-coherent sheaves, of properties and of schemes along flat covers |
| [`MoreOnMorphisms/`](library/SchemeTheory/MoreOnMorphisms/) | 37 | 1 | 294 | étale coverings and finite locally free coverings |
| [`MoreOnFlatness/`](library/SchemeTheory/MoreOnFlatness/) | 38 | 0 | 203 | flattening, purity, generic flatness |
| [`GroupoidSchemes/`](library/SchemeTheory/GroupoidSchemes/) | 39 | 1 | 132 | abelian varieties of dimension one, the Poincaré sheaf |
| [`MoreOnGroupoidSchemes/`](library/SchemeTheory/MoreOnGroupoidSchemes/) | 40 | 0 | 32 | slicing and étale localization of groupoid schemes |
| [`EtaleMorphismsOfSchemes/`](library/SchemeTheory/EtaleMorphismsOfSchemes/) | 41 | 0 | 24 | unramified and étale morphisms, their functorial properties |
| [`ChowHomologyAndChernClasses/`](library/SchemeTheory/ChowHomologyAndChernClasses/) | 42 | 0 | 76 | cycles, lengths, rational equivalence, Chern classes |
| [`IntersectionTheory/`](library/SchemeTheory/IntersectionTheory/) | 43 | 0 | 2 | intersection multiplicities |
| [`PicardSchemesOfCurves/`](library/SchemeTheory/PicardSchemesOfCurves/) | 44 | 0 | 105 | the Picard functor of a curve, relative effective divisors |
| [`WeilCohomologyTheories/`](library/SchemeTheory/WeilCohomologyTheories/) | 45 | 0 | 2 | what the cycle classes use |
| [`AdequateModules/`](library/SchemeTheory/AdequateModules/) | 46 | 0 | 1 | adequate modules |
| [`DiscriminantsAndDifferents/`](library/SchemeTheory/DiscriminantsAndDifferents/) | 49 | 0 | 23 | the different, the trace and the canonical module of a quasi-finite morphism |
| [`DeRhamCohomology/`](library/SchemeTheory/DeRhamCohomology/) | 50 | 0 | 14 | the de Rham complex |
| [`LocalCohomology/`](library/SchemeTheory/LocalCohomology/) | 51 | 0 | 8 | cohomology with support, depth |
| [`AlgebraicAndFormalGeometry/`](library/SchemeTheory/AlgebraicAndFormalGeometry/) | 52 | 0 | 44 | formal functions, algebraization of formal sheaves |
| [`AlgebraicCurves/`](library/SchemeTheory/AlgebraicCurves/) | 53 | 9 | 54 | plane cubics, conics, regular curves that are not smooth, proper flat models |
| [`ResolutionOfSurfaces/`](library/SchemeTheory/ResolutionOfSurfaces/) | 54 | 0 | 7 | dominating blowups, rational singularities |
| [`SemistableReduction/`](library/SchemeTheory/SemistableReduction/) | 55 | 0 | 2 | models of curves |
| [`FunctorsAndMorphisms/`](library/SchemeTheory/FunctorsAndMorphisms/) | 56 | 0 | 13 | functors between categories of quasi-coherent sheaves |
| [`FundamentalGroupsOfSchemes/`](library/SchemeTheory/FundamentalGroupsOfSchemes/) | 58 | 0 | 1 | finite étale covers |
| [`EtaleCohomology/`](library/SchemeTheory/EtaleCohomology/) | 59 | 0 | 85 | the étale site, its points, étale cohomology and quasi-coherent sheaves |
| [`ProEtaleCohomology/`](library/SchemeTheory/ProEtaleCohomology/) | 61 | 0 | 7 | weakly étale maps, w-local rings |
| [`RelativeCycles/`](library/SchemeTheory/RelativeCycles/) | 62 | 0 | 4 | specialization of cycles |
| [`ToricSchemes/`](library/SchemeTheory/ToricSchemes/) |  | 10 | 0 | fans, their refinements and the toric schemes of fans |

### 3. Algebraic space theory

| Folder | Chapter | Our files | From AxiomMath | Contents |
|---|---|---|---|---|
| [`AlgebraicSpaces/`](library/AlgebraicSpaceTheory/AlgebraicSpaces/) | 65 | 4 | 149 | the definitions that the preprints use, fibre products of the big site |
| [`PropertiesOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/) | 66 | 62 | 797 | étale charts, points, dimension, regularity, quasi-excellence, Cohen–Macaulay spaces, modules |
| [`MorphismsOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/) | 67 | 20 | 373 | quasi-affine and smooth morphisms, closed subspaces, faithfully flat morphisms |
| [`DecentAlgebraicSpaces/`](library/AlgebraicSpaceTheory/DecentAlgebraicSpaces/) | 68 | 3 | 128 | closed points, residual spaces |
| [`CohomologyOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/CohomologyOfAlgebraicSpaces/) | 69 | 6 | 259 | higher direct images, countably generated modules, sections of filtered colimits |
| [`LimitsOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/) | 70 | 2 | 241 | modules of finite type, embeddings into spectra of symmetric algebras |
| [`DivisorsOnAlgebraicSpaces/`](library/AlgebraicSpaceTheory/DivisorsOnAlgebraicSpaces/) | 71 | 4 | 144 | projective bundles, projective morphisms over an affine base |
| [`AlgebraicSpacesOverFields/`](library/AlgebraicSpaceTheory/AlgebraicSpacesOverFields/) | 72 | 6 | 19 | integral and proper spaces, field extensions, the Euler characteristic |
| [`TopologiesOnAlgebraicSpaces/`](library/AlgebraicSpaceTheory/TopologiesOnAlgebraicSpaces/) | 73 | 0 | 15 | étale, fppf and fpqc coverings of algebraic spaces |
| [`DescentAndAlgebraicSpaces/`](library/AlgebraicSpaceTheory/DescentAndAlgebraicSpaces/) | 74 | 1 | 94 | disjoint unions of open subspaces |
| [`MoreOnMorphismsOfSpaces/`](library/AlgebraicSpaceTheory/MoreOnMorphismsOfSpaces/) | 76 | 3 | 122 | Gorenstein morphisms, thickenings |
| [`FlatnessOnAlgebraicSpaces/`](library/AlgebraicSpaceTheory/FlatnessOnAlgebraicSpaces/) | 77 | 0 | 19 | flat locus, universal flatness and purity on algebraic spaces |
| [`GroupoidsInAlgebraicSpaces/`](library/AlgebraicSpaceTheory/GroupoidsInAlgebraicSpaces/) | 78 | 0 | 19 | groupoids and equivalence relations in algebraic spaces, their quotients |
| [`MoreOnGroupoidsInSpaces/`](library/AlgebraicSpaceTheory/MoreOnGroupoidsInSpaces/) | 79 | 0 | 84 | finite and quasi-finite groupoids, slicing, étale localization |
| [`Bootstrap/`](library/AlgebraicSpaceTheory/Bootstrap/) | 80 | 0 | 12 | sheaves with a flat cover are algebraic spaces |
| [`PushoutsOfAlgebraicSpaces/`](library/AlgebraicSpaceTheory/PushoutsOfAlgebraicSpaces/) | 81 | 0 | 42 | pushouts, elementary distinguished squares, gluing along a closed subspace |
| [`ChowGroupsOfSpaces/`](library/AlgebraicSpaceTheory/ChowGroupsOfSpaces/) | 82 | 0 | 12 | cycles, flat pullback, proper pushforward |
| [`SimplicialSpaces/`](library/AlgebraicSpaceTheory/SimplicialSpaces/) | 85 | 0 | 2 | sheaves and cohomology on simplicial algebraic spaces |
| [`FormalAlgebraicSpaces/`](library/AlgebraicSpaceTheory/FormalAlgebraicSpaces/) | 87 | 0 | 6 | formal algebraic spaces and completions |
| [`AlgebraizationOfFormalSpaces/`](library/AlgebraicSpaceTheory/AlgebraizationOfFormalSpaces/) | 88 | 0 | 3 | formal modifications |
| [`ResolutionOfSurfacesRevisited/`](library/AlgebraicSpaceTheory/ResolutionOfSurfacesRevisited/) | 89 | 0 | 2 | modifications of two-dimensional spaces |
| [`ToricSpaces/`](library/AlgebraicSpaceTheory/ToricSpaces/) |  | 2 | 0 | toric schemes of fans as algebraic spaces |

### 4. Triangulated categories

| Folder | Chapter | Our files | From AxiomMath | Contents |
|---|---|---|---|---|
| [`TriangulatedCategories/`](library/TriangulatedCategories/) itself |  | 16 | 0 | the definitions, functors, triangles, Postnikov systems |
| [`Generation/`](library/TriangulatedCategories/Generation/) |  | 21 | 0 | compact and classical generators, thick and localizing subcategories |
| [`Linear/`](library/TriangulatedCategories/Linear/) |  | 3 | 0 | growth of Hom groups, Serre duality |
| [`Mates/`](library/TriangulatedCategories/Mates/) |  | 20 | 0 | the calculus of mates for adjoint functors and pseudofunctors |
| [`OrthogonalDecomposition/`](library/TriangulatedCategories/OrthogonalDecomposition/) |  | 4 | 0 | orthogonal decompositions, indecomposable objects |
| [`PreferredEquivalence/`](library/TriangulatedCategories/PreferredEquivalence/) |  | 4 | 0 | the preferred equivalence class of t-structures |
| [`TStructure/`](library/TriangulatedCategories/TStructure/) |  | 3 | 0 | torsion modules, sums of cohomology objects |
| [`TwoCategory/`](library/TriangulatedCategories/TwoCategory/) |  | 5 | 0 | the 2-category of triangulated categories |
| [`VerdierLocalization/`](library/TriangulatedCategories/VerdierLocalization/) |  | 14 | 0 | Verdier quotients, adjoints of the inclusion of a kernel |
| [`WeakApproximability/`](library/TriangulatedCategories/WeakApproximability/) |  | 43 | 0 | recollements, glued t-structures, weak approximability and its gluing |

### 5. Derived categories in geometry

| Folder | Chapter | Our files | From AxiomMath | Contents |
|---|---|---|---|---|
| [`Scheme/DerivedCategoriesOfSchemes/`](library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfSchemes/) | 36 | 52 | 469 | derived direct and inverse images, derived global sections, supports, perfect complexes |
| [`Scheme/DualizingComplexes/`](library/DerivedCategoriesInGeometry/Scheme/DualizingComplexes/) | 47 | 4 | 126 | normalized dualizing complexes, the derived category with supports of a ring |
| [`Scheme/DualityForSchemes/`](library/DerivedCategoriesInGeometry/Scheme/DualityForSchemes/) | 48 | 39 | 302 | Gorenstein morphisms, dualizing complexes over a field, the adjoint triple |
| [`Scheme/DerivedCategoriesOfVarieties/`](library/DerivedCategoriesInGeometry/Scheme/DerivedCategoriesOfVarieties/) | 57 | 8 | 89 | Beilinson's resolution, resolutions of the diagonal, finiteness of morphisms, points of curves |
| [`Scheme/CanonicalDivisors/`](library/DerivedCategoriesInGeometry/Scheme/CanonicalDivisors/) |  | 56 | 0 | canonical and crepant divisors, discrepancies, pairs |
| [`Scheme/WeakApproximability/`](library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/) |  | 7 | 0 | weak approximability of the derived category of a ring, with supports |
| [`AlgebraicSpace/DerivedCategoriesOfSpaces/`](library/DerivedCategoriesInGeometry/AlgebraicSpace/DerivedCategoriesOfSpaces/) | 75 | 195 | 320 | derived inverse and direct images, base change, internal Hom, mates, coherent complexes, supports |
| [`AlgebraicSpace/DualityForSpaces/`](library/DerivedCategoriesInGeometry/AlgebraicSpace/DualityForSpaces/) | 86 | 6 | 25 | dualizing complexes, trace maps |
| [`AlgebraicSpace/PreferredEquivalence/`](library/DerivedCategoriesInGeometry/AlgebraicSpace/PreferredEquivalence/) |  | 3 | 0 | the standard t-structure is in the preferred equivalence class |
| [`AlgebraicSpace/WeakApproximability/`](library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/) |  | 17 | 0 | weak approximability of the derived category of an algebraic space, with supports |

### 6. Topics for derived categories in geometry

| Folder | Chapter | Our files | From AxiomMath | Contents |
|---|---|---|---|---|
| [`BaseChange/`](library/TopicsForDerivedCategoriesInGeometry/BaseChange/) |  | 30 | 0 | base change for adjoints, bounded coherent complexes, properness |
| [`DirectImageLocalization/`](library/TopicsForDerivedCategoriesInGeometry/DirectImageLocalization/) |  | 93 | 0 | the direct image as a localization of bounded coherent categories |
| [`Duality/`](library/TopicsForDerivedCategoriesInGeometry/Duality/) |  | 83 | 0 | Grothendieck duality, relative Serre functors, duality over a field |
| [`Perfectness/`](library/TopicsForDerivedCategoriesInGeometry/Perfectness/) |  | 47 | 0 | pointwise criteria for perfect complexes, the perfect locus, generators |
| [`Reflexivity/`](library/TopicsForDerivedCategoriesInGeometry/Reflexivity/) |  | 15 | 0 | derived reflexivity |
| [`RelativelyPerfect/`](library/TopicsForDerivedCategoriesInGeometry/RelativelyPerfect/) |  | 16 | 0 | relatively perfect complexes |
| [`RelativelyQuasiPerfect/`](library/TopicsForDerivedCategoriesInGeometry/RelativelyQuasiPerfect/) |  | 25 | 0 | relatively quasi-perfect complexes, the functor $f^!$ and its base change |
| [`FourierMukaiTheory/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/) itself |  | 2 | 0 | the main theorems of [GL26], gathered |
| [`FourierMukaiTheory/BaseChange/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/BaseChange/) |  | 18 | 0 | base change of integral transforms, adjoint kernels |
| [`FourierMukaiTheory/Equivalence/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Equivalence/) |  | 8 | 0 | full faithfulness and equivalences under base change |
| [`FourierMukaiTheory/Examples/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Examples/) |  | 166 | 0 | identity kernels, spherical twists, elliptic fibrations, Poincaré bundles, projective bundles |
| [`FourierMukaiTheory/IntegralTransform/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/IntegralTransform/) |  | 37 | 0 | kernels, integral transforms, convolution, linearity over the base |
| [`FourierMukaiTheory/Invariance/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Invariance/) |  | 30 | 0 | what Fourier–Mukai partners share: smoothness, Gorensteinness, dimension, depth |
| [`FourierMukaiTheory/Openness/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/) |  | 21 | 0 | openness and base change of the Fourier–Mukai loci |
| [`FourierMukaiTheory/ProjectiveSchemes/`](library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/ProjectiveSchemes/) |  | 14 | 0 | equivalences of projective schemes are integral transforms |
| [`SingularityTheory/CompleteIntersection/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/CompleteIntersection/) |  | 90 | 0 | operators on Ext, finite generation, growth, derived invariance of local complete intersections |
| [`SingularityTheory/Examples/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/Examples/) |  | 21 | 0 | dual numbers, inseparable curves, an arithmetic conic bundle |
| [`SingularityTheory/LocalRings/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/LocalRings/) |  | 33 | 0 | Betti numbers, complexity and deviations of local rings, minimal acyclic closures |
| [`SingularityTheory/RationalSingularities/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/RationalSingularities/) |  | 2 | 0 | rational singularities |
| [`SingularityTheory/SingularityCategory/`](library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/SingularityCategory/) |  | 24 | 0 | singularity categories, germwise Fourier–Mukai loci, the ideal sheaf of the diagonal |
