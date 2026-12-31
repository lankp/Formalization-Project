/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedRightAdjointDuality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import SchemeTheory.MorphismsOfSchemes.AffineSpaceImmersion.Projective
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedQuasicoherentDerivedSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenSubobjects
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QuasiSeparated
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.SchemeCase
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import Preliminaries.Tags.StacksAttribute

/-!
# The right adjoint of the derived direct image for schemes and algebraic spaces

Let `f` be a morphism of quasi-compact quasi-separated schemes. The derived direct images on
`D_QCoh` of the schemes and on `D_QCoh` of the algebraic spaces they represent agree, and so do
their right adjoints.

## Main results

* `AlgebraicGeometry.Space.representedRightAdjointIso`: the comparison of the right adjoints.

## References

* [Stacks Project, Tag 0E6E](https://stacks.math.columbia.edu/tag/0E6E)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
* [Stacks Project, Tag 08GH](https://stacks.math.columbia.edu/tag/08GH)
* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
  (hXqc : IsQuasiCompactSpace B S hS (yoneda.obj T'))
  (hXqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T'))
  (hYqc : IsQuasiCompactSpace B S hS (yoneda.obj T))
  (hYqs : IsAbsolutelyQuasiSeparated B S hS (yoneda.obj T))

include hXqc hYqs in
/-- A morphism of schemes from a quasi-compact to a quasi-separated one is quasi-compact as a
morphism of algebraic spaces. -/
theorem representedSpaceMap_isQuasiCompact :
    IsQuasiCompact B S hS (representedSpaceMap B S hS g).hom :=
  isQuasiCompact_of_isQuasiCompactSpace B S hS (representedSpace T).2 hYqs hXqc
    (representedSpaceMap B S hS g).hom

include hXqs in
/-- A morphism of schemes with quasi-separated source is quasi-separated as a morphism of algebraic
spaces. -/
theorem representedSpaceMap_isQuasiSeparated :
    IsQuasiSeparated B S hS (representedSpaceMap B S hS g).hom :=
  isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS
    (representedSpace T').2 hXqs (representedSpaceMap B S hS g).hom

/-- The derived direct image on `D_QCoh` of a quasi-compact quasi-separated morphism of schemes with
quasi-compact target agrees with that of the morphism of algebraic spaces. -/
def representedQcqsRestrictedDerivedPushforwardIso [CompactSpace (B.inclusion.obj T.left)]
    [QuasiCompact (B.inclusion.map g.left)] [QuasiSeparated (B.inclusion.map g.left)]
    (hfqc : IsQuasiCompact B S hS (representedSpaceMap B S hS g).hom)
    (hfqs : IsQuasiSeparated B S hS (representedSpaceMap B S hS g).hom) :
    DCAG.Duality.DerivedPushforward.qcqsRestrictedDerivedPushforward (B.inclusion.map g.left) ⋙
        (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor ≅
      (representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ⋙
        quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g) hfqc hfqs :=
  representedQuasicoherentDerivedPushforwardIsoOfCompιIso g hfqc hfqs
    (@DCAG.Duality.DerivedPushforward.qcqsRestrictedDerivedPushforward _ _
      (B.inclusion.map g.left)
      ‹_› ‹_› (inferInstanceAs (CompactSpace (B.inclusion.obj T.left))))
    (ObjectProperty.liftCompιIso _ _ _)

/-- Let `g` be a morphism of quasi-compact quasi-separated schemes of the site. The right adjoint of
the derived direct image on `D_QCoh` of the schemes agrees with that on `D_QCoh` of the algebraic
spaces they represent. -/
@[stacks 0E6E]
def representedRightAdjointIso :
    haveI : CompactSpace (B.inclusion.obj T'.left) :=
      compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hXqc
    haveI : QuasiSeparatedSpace (B.inclusion.obj T'.left) :=
      (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T').1 hXqs
    haveI : CompactSpace (B.inclusion.obj T.left) :=
      compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hYqc
    haveI : QuasiSeparatedSpace (B.inclusion.obj T.left) :=
      (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T).1 hYqs
    haveI :=
      DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_qcqs
        (B.inclusion.map g.left)
    haveI := isLeftAdjoint_quasicoherentDerivedPushforward (representedSpaceMap B S hS g)
      hXqc hXqs hYqs
    (DCAG.Duality.DerivedPushforward.qcqsRestrictedDerivedPushforward
        (B.inclusion.map g.left)).rightAdjoint ⋙
        (representedDualityQuasicoherentDerivedEquivalence B S hS T').functor ≅
      (representedDualityQuasicoherentDerivedEquivalence B S hS T).functor ⋙
        (quasicoherentDerivedPushforward B S hS (representedSpaceMap B S hS g)
          (representedSpaceMap_isQuasiCompact g hXqc hYqs)
          (representedSpaceMap_isQuasiSeparated g hXqs)).rightAdjoint :=
  haveI : CompactSpace (B.inclusion.obj T'.left) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hXqc
  haveI : QuasiSeparatedSpace (B.inclusion.obj T'.left) :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T').1 hXqs
  haveI : CompactSpace (B.inclusion.obj T.left) :=
    compactSpace_of_isQuasiCompactSpace_yoneda_obj B S hS hYqc
  haveI : QuasiSeparatedSpace (B.inclusion.obj T.left) :=
    (isAbsolutelyQuasiSeparated_yoneda_iff_quasiSeparatedSpace B S hS T).1 hYqs
  haveI := DCAG.Duality.DerivedPushforward.isLeftAdjoint_qcqsRestrictedDerivedPushforward_of_qcqs
    (B.inclusion.map g.left)
  haveI := isLeftAdjoint_quasicoherentDerivedPushforward (representedSpaceMap B S hS g)
    hXqc hXqs hYqs
  (CatCommSq.hInv (representedDualityQuasicoherentDerivedEquivalence B S hS T).symm _ _
    (representedDualityQuasicoherentDerivedEquivalence B S hS T').symm
    ⟨(conjugateIsoEquiv
      ((representedDualityQuasicoherentDerivedEquivalence B S hS T').toAdjunction.comp
        (Adjunction.ofIsLeftAdjoint _))
      ((Adjunction.ofIsLeftAdjoint _).comp
        (representedDualityQuasicoherentDerivedEquivalence B S hS T).toAdjunction)
      (representedQcqsRestrictedDerivedPushforwardIso g
        (representedSpaceMap_isQuasiCompact g hXqc hYqs)
        (representedSpaceMap_isQuasiSeparated g hXqs))).symm⟩).iso.symm

end AlgebraicGeometry.Space
