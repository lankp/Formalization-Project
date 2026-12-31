/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedInvertibleTrivial
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback

/-!
# The Zariski restriction of the module associated with a quasi-coherent module

Let `U` be a scheme and `h_U` the algebraic space it represents.  A quasi-coherent
$\mathcal{O}_U$-module `F` has an associated module on the small étale site of `h_U`; its
restriction to the Zariski site of `U` is `F`.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiRestrictionAssociatedModuleIso`

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03DX, 0GN7.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The restriction to the scheme `U` of the module on the algebraic space `h_U` associated with a
quasi-coherent module `F` is `F` (Stacks 03DX, 0GN7). -/
def representedZariskiRestrictionAssociatedModuleIso (U : BigFppfOver B S hS)
    (F : ((BigFppfOver.toScheme B S hS).obj U).Modules) (hF : F.IsQuasicoherent) :
    representedZariskiRestriction B S hS U (isAlgebraicSpace_yoneda B S hS U)
      ((representedAssociatedModule B S hS U (isAlgebraicSpace_yoneda B S hS U)).obj F) ≅ F :=
  restrictToChartIsoIdChartRestriction B S hS U _ ≪≫
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).mapIso
        ((representedSmallEtaleModuleEquivalence B S hS U).unitIso.app _).symm ≪≫
    (@asIso _ _ _ _ _ (_root_.AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent
      (associatedBigEtaleSite B) ((BigFppfOver.toScheme B S hS).obj U) U.left.property
        ⟨F, hF⟩)).symm

end AlgebraicGeometry.Space
