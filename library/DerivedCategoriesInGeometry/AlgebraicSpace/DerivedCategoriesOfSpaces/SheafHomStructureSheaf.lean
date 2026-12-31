/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.FlatIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.AffineDerivedPushforwardPullbackTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedSheafHomDinaturality
public import Preliminaries.Categories.Monoidal.TensorUnitRightAdjoint

/-!
# The derived internal Hom out of the structure sheaf of an algebraic space

For an algebraic space `X` and an object `P` of `D(𝒪_X)` isomorphic to `𝒪_X`, there is an
isomorphism `R𝓗om(P, 𝒪_X) ≅ P` under which the endomorphism `R𝓗om(g, 𝒪_X)` induced by an
endomorphism `g` of `P` corresponds to `g`.

## Main results

* `AlgebraicGeometry.Space.exists_iso_sheafHom_structureDerived`: the isomorphism
  `R𝓗om(P, 𝒪_X) ≅ P` and its compatibility with the endomorphisms of `P`.

## Implementation notes

AxiomMath's monoidal structure `smallEtaleDerivedMonoidal X` on `D(𝒪_X)` is not an instance; it is
passed explicitly.  The statement is deduced from
`CategoryTheory.MonoidalCategory.exists_iso_map_op_app_comp_hom_eq`, with AxiomMath's adjunction
`smallEtaleDerivedTensorSheafHomAdjunction` (Stacks 08J8) and its dinaturality
`smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural`.

## References

* [Stacks Project, Tag 08J8](https://stacks.math.columbia.edu/tag/08J8)
-/

public noncomputable section

open CategoryTheory Opposite MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} (X : AlgebraicSpaces B S hS)

/-- The unit of the monoidal structure of `D(𝒪_X)` is the structure sheaf in degree `0`. -/
theorem tensorUnit_smallEtaleDerivedMonoidal :
    @MonoidalCategoryStruct.tensorUnit _ _ (smallEtaleDerivedMonoidal X).toMonoidalCategoryStruct =
      structureDerived X :=
  rfl

/-- **`R𝓗om(P, 𝒪_X) ≅ P` for `P ≅ 𝒪_X`, compatibly with the endomorphisms of `P`.**  For an
object `P` of `D(𝒪_X)` isomorphic to the structure sheaf there is an isomorphism
`R𝓗om(P, 𝒪_X) ≅ P` under which `R𝓗om(g, 𝒪_X)` corresponds to `g`, for every endomorphism `g` of
`P`. -/
theorem exists_iso_sheafHom_structureDerived
    {P : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))}
    (u : P ≅ structureDerived X) :
    ∃ v : ((smallEtaleDerivedSheafHom B S hS X).obj (op P)).obj (structureDerived X) ≅ P,
      ∀ g : P ⟶ P,
        ((smallEtaleDerivedSheafHom B S hS X).map g.op).app (structureDerived X) ≫ v.hom =
          v.hom ≫ g :=
  @exists_iso_map_op_app_comp_hom_eq _ _ (smallEtaleDerivedMonoidal X)
    (smallEtaleDerivedTensor B S hS X) (curriedTensor_smallEtaleDerivedMonoidal X)
    (structureDerived X) (tensorUnit_smallEtaleDerivedMonoidal X)
    (smallEtaleDerivedSheafHom B S hS X) (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
    (smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural B S hS X) P u

end AlgebraicGeometry.Space
