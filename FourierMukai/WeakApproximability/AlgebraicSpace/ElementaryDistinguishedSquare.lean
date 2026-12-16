/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Supported.Basic
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.SiteCoherenceFiniteFamilies
import StacksFrontier.AlgebraicGeometry.Spaces.Deformations.DerivedExistenceSupportedVanishing
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPullbackSupport
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardEtaleBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardSupport
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportEtaleRestriction
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjointBoundedBelow
import StacksFrontier.AlgebraicGeometry.Spaces.HigherDirectImageUniformBound
import StacksFrontier.AlgebraicGeometry.Spaces.ModuleSectionsWithSupport
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompact
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ApproximationQcqs
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.CompactHomVanishing
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackPerfect
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DetectingBoundedBelow
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.ElementaryDistinguishedSquare
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InductionPrinciple.EnlargementInduction
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectCompactQcqs
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedAffinePullbackGenerator
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplementClauses
import StacksFrontier.AlgebraicGeometry.Spaces.PseudoCoherent.CoherentCohomologyEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.QuasiCompactSupport
import StacksFrontier.AlgebraicGeometry.Spaces.QuasicoherentDerivedPushforwardDirectSums
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModulePullbackEtale
import StacksFrontier.AlgebraicGeometry.Spaces.SpectralPoints
import StacksFrontier.AlgebraicGeometry.Spaces.VanishingAboveTheDimensionInduction
import StacksFrontier.AlgebraicGeometry.Spaces.WeaklyAssociatedVanishingConverse
import StacksFrontier.AlgebraicGeometry.Topologies.CoherentKernelOnSite
import StacksFrontier.CategoryTheory.Sites.Cohomology.ModulesOnACategory.CartesianObjectsTriangulatedSubcategory
import StacksFrontier.CategoryTheory.Sites.Cohomology.Perfect.PseudoCoherenceAndTorAmplitudeGeneral
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.DistinguishedTriangles
import StacksFrontier.CategoryTheory.Sites.Cohomology.PseudoCoherent.Summands
import StacksFrontier.CategoryTheory.Triangulated.BrownRepresentabilityShrinkHoms
import StacksFrontier.CategoryTheory.Triangulated.RightAdjointCoproducts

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
-/
