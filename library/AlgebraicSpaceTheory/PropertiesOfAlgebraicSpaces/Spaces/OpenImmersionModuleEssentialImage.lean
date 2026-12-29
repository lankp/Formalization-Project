/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionModuleEssentialImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModuleEssentialImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyInjectiveSetEssentialImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkCohomologyMap
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.Source
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAssociatedModuleEtalePullback
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.AssociatedShiftFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionAtLocalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffineAssociatedModuleStalk
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.TorIndependenceEtaleLocal
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityDualizingComplexes.FlatBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardSupport

/-!
# The essential image of the direct image of modules along an open immersion

Let `j : U ⟶ X` be an open immersion of algebraic spaces over a scheme `S`.  The direct image
`j_*` of `𝒪`-modules is fully faithful
(`AlgebraicGeometry.Space.fullyFaithfulModulePushforwardOfIsOpenImmersion`), so an
`𝒪_X`-module `G` is a direct image along `j` exactly when the unit `G ⟶ j_*j^*G` of the
adjunction of Stacks 03LU is invertible.  This file proves that it is invertible as soon as the
support of `G` is a closed subset of `|X|` contained in the image of `|U|`.

Invertibility is tested on the fibres at the geometric points of `X`.  At a geometric point lying
over the image of `|U|` the point comes from a geometric point of `U`; there the inverse image of
the unit is invertible by the triangle identity, the counit being invertible, the fibre of an
inverse image is the base change of the fibre at the image point (Stacks 05VQ), and the
homomorphism of stalk rings along the étale morphism `j` is bijective.  At a geometric point off
the image of `|U|` both fibres vanish: that of `G` because the point is off its support, and that
of `j_*j^*G` because its support lies in the closed set `Supp(G)`.

The closedness of the support cannot be dropped: if the support of `G` is contained in the image
of `|U|` without being closed in `|X|`, the direct image `j_*j^*G` may acquire support on its
closure, as for the extension by zero of `𝒪_U` along the inclusion of an open subscheme.

## Main results

* `AlgebraicGeometry.Space.isIso_modulePullbackAdjunction_counit_of_isOpenImmersion`: the counit
  `j^*j_*F ⟶ F` is invertible.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 05VQ](https://stacks.math.columbia.edu/tag/05VQ)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {U X : AlgebraicSpaces B S hS}

/-- **The counit along an open immersion is invertible.**  For an open immersion
`j : U ⟶ X` of algebraic spaces and every `𝒪_U`-module `F`, the counit `j^*j_*F ⟶ F` of the
adjunction of Stacks 03LU is an isomorphism: the right adjoint `j_*` is fully faithful. -/
theorem isIso_modulePullbackAdjunction_counit_of_isOpenImmersion (j : U ⟶ X)
    (hj : IsOpenImmersion B S hS j.hom) (F : Modules.{u, u} B S hS U.1 U.2) :
    IsIso ((modulePullbackAdjunction B S hS j).counit.app F) :=
  have := (fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj).full
  have := (fullyFaithfulModulePushforwardOfIsOpenImmersion B S hS j hj).faithful
  inferInstance

end AlgebraicGeometry.Space

end
