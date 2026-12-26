/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Supported.Basic
public import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteCoherenceFiniteFamilies
public import StacksFrontier.AlgebraicGeometry.Spaces.Deformations.DerivedExistenceSupportedVanishing
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPullbackSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardEtaleBaseChange
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportEtaleRestriction
public import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBoundedBelow
public import StacksFrontier.AlgebraicGeometry.Spaces.HigherDirectImageUniformBound
public import StacksFrontier.AlgebraicGeometry.Spaces.ModuleSectionsWithSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ApproximationQcqs
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.CompactHomVanishing
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ElementaryDistinguishedSquare
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InductionPrinciple.EnlargementInduction
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectCompactQcqs
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedAffinePullbackGenerator
public import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplementClauses
public import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.CoherentCohomologyEquivalence
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactSupport
public import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardDirectSums
public import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackEtale
public import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints
public import StacksFrontier.AlgebraicGeometry.Spaces.VanishingAboveTheDimensionInduction
public import StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedVanishingConverse
public import StacksFrontier.AlgebraicGeometry.Topologies.CoherentKernelOnSite
public import StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianObjectsTriangulatedSubcategory
public import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PseudoCoherenceAndTorAmplitudeGeneral
public import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.DistinguishedTriangles
public import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.Summands
public import StacksFrontier.CategoryTheory.Triangulated.BrownRepresentabilityShrinkHoms
public import StacksFrontier.CategoryTheory.Triangulated.RightAdjointCoproducts

/-!
# Elementary distinguished squares of algebraic spaces

The AxiomMath modules used by the LP26 files over algebraic spaces
(`FourierMukai/WeakApproximability/AlgebraicSpace/`: Lemmas 5.5 to 5.9, Proposition 5.8,
Corollary 1.2, and GL26 Lemmas A.4, A.6) for elementary distinguished squares
`(U ⊆ W, fV : V ⟶ W)` (Stacks 08GM), whose parts as objects and morphisms of
`AlgebraicSpaces B S hS` are AxiomMath's `edsEtale`, `edsEtaleHom`, `isEtale_edsEtaleHom`,
`edsOpen` and `edsOpenHom` (`Spaces/Perfect/MayerVietoris.lean`), and the AxiomMath modules whose
theorems these files use by name: among others Stacks 09M8
(`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`), 09MB
(`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`), 08FB, 08FA, 0AFJ, 08HP
(`AlgebraicGeometry.Space.approximationByPerfectComplexes_of_qcqs`), 073B, 08IK, 079Q, 0A8G,
08GF, 08H6, 08GG, 09IT and 03DL.

## References

* [GL26] Lemmas A.4 and A.6.
* [LP26] Proposition 5.8, Corollary 1.2, Lemmas 5.5 to 5.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 08GM, 09M8.
-/

public section
