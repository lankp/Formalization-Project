/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.HigherDirectImageUniformBound
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ModuleSectionsWithSupport
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.VanishingAboveTheDimensionInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.ElementaryDistinguishedSquare
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Deformations.DerivedExistenceSupportedVanishing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedPullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportEtaleRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CoherentCohomologyEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CompactHomVanishing
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackPerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DetectingBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectCompactQcqs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardEtaleBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardDirectSums
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.Basic
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedAffinePullbackGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplementClauses
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBoundedBelow
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsTriangulatedSubcategory
public import Preliminaries.CohomologyOnSites.Perfect.PseudoCoherenceAndTorAmplitudeGeneral
public import Preliminaries.CohomologyOnSites.PseudoCoherent.DistinguishedTriangles
public import Preliminaries.CohomologyOnSites.PseudoCoherent.Summands
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import Preliminaries.DerivedCategories.RightAdjointCoproducts
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceFiniteFamilies
public import Preliminaries.ModulesOnSites.Topologies.CoherentKernelOnSite

/-!
# Elementary distinguished squares of algebraic spaces

The AxiomMath modules used by the LP26 files over algebraic spaces
(`library/DerivedCategoriesInGeometry/AlgebraicSpace/WeakApproximability/`: Lemmas 5.5 to 5.9,
Proposition 5.8, Corollary
1.2, and GL26 Lemmas A.4, A.6) for elementary distinguished squares `(U ⊆ W, fV : V ⟶ W)` (Stacks
08GM), whose parts as objects and morphisms of `AlgebraicSpaces B S hS` are AxiomMath's `edsEtale`,
`edsEtaleHom`, `isEtale_edsEtaleHom`, `edsOpen` and `edsOpenHom`
(`Spaces/Perfect/MayerVietoris.lean`), and the AxiomMath modules whose theorems these files use:
among others Stacks 09M8 (`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`), 09MB
(`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`), 08FB, 08FA, 0AFJ, 08HP
(`AlgebraicGeometry.Space.approximationByPerfectComplexes_of_qcqs`), 073B, 08IK, 079Q, 0A8G, 08GF,
08H6, 08GG, 09IT and 03DL.

## References

* [GL26] Lemmas A.4 and A.6.
* [LP26] Proposition 5.8, Corollary 1.2, Lemmas 5.5 to 5.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08GM, 09M8.
-/

public section
