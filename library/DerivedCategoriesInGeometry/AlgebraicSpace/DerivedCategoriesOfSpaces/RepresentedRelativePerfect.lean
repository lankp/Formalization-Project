/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RepresentedRelativePerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocalTorDimensionCanonicalCertificate
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectObject
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectCanonical
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariskiLocalTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedZariskiPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor

/-!
# Relatively perfect complexes on a scheme and on its small étale site

## Main results

* `AlgebraicGeometry.Space.isPerfectRelativeToCanonical_representedZariskiDerivedPullback_iff`: let
  `X ⟶ Y` be a flat morphism of schemes that is locally of finite presentation. A complex on `X` is
  `Y`-perfect if and only if its pullback to the small étale site is `Y`-perfect.

## References

* [Stacks Project, Tag 0DI0](https://stacks.math.columbia.edu/tag/0DI0)
* [Stacks Project, Tag 0DKN](https://stacks.math.columbia.edu/tag/0DKN)
-/
@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Space.sheafTensor_additive_inverseImageRingedSite_over
  AlgebraicGeometry.Space.sheafTensor_obj_additive_inverseImageRingedSite_over
  AlgebraicGeometry.Space.hasMapBifunctor_sheafTensor_inverseImageRingedSite_over

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {T T' : BigFppfOver B S hS}
  (g : T ⟶ T')

/-- Let `X ⟶ Y` be a flat morphism of schemes that is locally of finite presentation and `E` in
`D(𝒪_X)`. The pullback `Lε^* E` to the small étale site is `Y`-perfect if and only if `E` is. -/
theorem isPerfectRelativeToCanonical_representedZariskiDerivedPullback_iff
    [Flat ((BigFppfOver.toScheme B S hS).map g)]
    [LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map g)]
    (hfl : IsFlat B S hS (representedSpaceMap B S hS g).hom)
    (hlfp : IsLocallyOfFinitePresentation B S hS (representedSpaceMap B S hS g).hom)
    (E : DerivedCategory (representedScheme B S hS T).Modules) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS (representedSpaceMap B S hS g) hfl hlfp
        ((representedZariskiDerivedPullback B S hS T).obj E) ↔
      ((BigFppfOver.toScheme B S hS).map g).IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
          (RingedSpace.inverseImage
            (representedScheme B S hS T').toRingedSpace
            ((BigFppfOver.toScheme B S hS).map g).base)) E :=
  and_congr (isPseudoCoherent_representedZariskiDerivedPullback_iff T E)
    ((locallyHasFiniteTorDimension_derivedScalarRestriction_iff_representedZariskiDerivedPullback g
      (canonicalSliceDerivedTensorProduct B S hS (representedSpaceMap B S hS g)) E).symm.trans
      (RingedSpace.locallyHasFiniteTorDimension_canonicalCertificate_iff.{u + 1, u + 1, u}
        _ _).symm)

end AlgebraicGeometry.Space

end
