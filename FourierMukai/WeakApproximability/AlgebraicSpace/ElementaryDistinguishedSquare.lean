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
# Elementary distinguished squares of algebraic spaces, as algebraic spaces and morphisms

The parts of an elementary distinguished square `(U ⊆ W, fV : V ⟶ W)` (Stacks 08GM) as objects
and morphisms of `AlgebraicSpaces B S hS`, used by the LP26 files over algebraic spaces
(`FourierMukai/WeakApproximability/AlgebraicSpace/`: Lemmas 5.5 to 5.9, Proposition 5.8,
Corollary 1.2, and GL26 Lemmas A.4, A.6).  The module also imports the AxiomMath modules whose
theorems these files use by name: among others Stacks 09M8
(`AlgebraicGeometry.Space.isCompactObject_iff_isPerfect`), 09MB
(`AlgebraicGeometry.Space.exists_hom_eq_zero_of_isCompactObject`), 08FB, 08FA, 0AFJ, 08HP
(`AlgebraicGeometry.Space.approximationByPerfectComplexes_of_qcqs`), 073B, 08IK, 079Q, 0A8G,
08GF, 08H6, 08GG, 09IT and 03DL.

## Main definitions

* `edsEtaleSpace hsq`, `edsEtaleMap hsq`: the étale algebraic space `V` and the étale morphism
  `V ⟶ W` (`isEtale_edsEtaleMap`);
* `edsOpenSpace hsq`, `edsOpenMap hsq`: the open subspace `U` and the open immersion `U ⟶ W`.

## Implementation notes

AxiomMath's `edsEtale`, `edsEtaleHom`, `isEtale_edsEtaleHom`, `edsOpen` and `edsOpenHom`
(`Spaces/Perfect/MayerVietoris.lean`) have the same bodies; that module is outside the import
closure of this one.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.Spaces.LP26

universe u

section EDS

variable {B S hS} {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}

/-- The étale algebraic space `V` of an elementary distinguished square `(U ⊆ W, fV : V ⟶ W)`:
the body of AxiomMath's `edsEtale B S hS hsq` (`Spaces/Perfect/MayerVietoris.lean`). -/
def edsEtaleSpace (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) :
    AlgebraicSpaces B S hS :=
  ⟨V, hsq.isAlgebraicSpace⟩

/-- The étale morphism `V ⟶ W` of an elementary distinguished square: the body of AxiomMath's
`edsEtaleHom B S hS hsq`. -/
def edsEtaleMap (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) :
    edsEtaleSpace hsq ⟶ W :=
  ObjectProperty.homMk fV

/-- The étale morphism of an elementary distinguished square is étale (AxiomMath's
`isEtale_edsEtaleHom`, whose proof is `hsq.isEtale`). -/
theorem isEtale_edsEtaleMap (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) :
    IsEtale B S hS (edsEtaleMap hsq).hom :=
  hsq.isEtale

/-- The open subspace `U` of an elementary distinguished square, as an algebraic space: the body
of AxiomMath's `edsOpen B S hS hsq`. -/
def edsOpenSpace (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) :
    AlgebraicSpaces B S hS :=
  ⟨Uo.toFunctor, hsq.isOpenSubspace.1⟩

/-- The open immersion `U ⟶ W` of an elementary distinguished square: the body of AxiomMath's
`edsOpenHom B S hS hsq`. -/
def edsOpenMap (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV) :
    edsOpenSpace hsq ⟶ W :=
  ObjectProperty.homMk Uo.ι

end EDS

end RelativeFM.Spaces.LP26
