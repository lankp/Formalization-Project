/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelocalizeDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelocalizeModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackKFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ExtLocalToGlobal
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedCategorySections
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedInternalHom
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.LeftTExactness
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryEquivalence
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension

/-!
# Derived categories of modules on an algebraic space viewed over a larger base

Let `g : T ⟶ S` be a morphism of a big fppf site and `X` an algebraic space over `T`. Let `Λ X` be
`X` viewed over `S`. The equivalence `Mod(𝒪_X) ≌ Mod(𝒪_{Λ X})` of
`AlgebraicGeometry.Space.relocalizeModulesEquivalence` gives an equivalence `D(𝒪_X) ≌ D(𝒪_{Λ X})`.

## Main definitions

* `AlgebraicGeometry.Space.relocalizeDerivedFunctor`: the functor `D(𝒪_X) ⥤ D(𝒪_{Λ X})`.

## Main results

* `AlgebraicGeometry.Space.isEquivalence_relocalizeDerivedFunctor`: it is an equivalence.
* `AlgebraicGeometry.Space.relocalizeDerivedFunctorFactors`,
  `AlgebraicGeometry.Space.relocalizeDerivedFunctorSingleIso`: its values on complexes and on
  modules in one degree.

## Tags

algebraic space, derived category, change of base
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) {T S : Scheme.{u}} (hT : B.Contains T) (hS : B.Contains S)
  (g : B.obj hT ⟶ B.obj hS) (X : (BigFppfOver B T hT)ᵒᵖ ⥤ Type u)
  (hX : IsAlgebraicSpace B T hT X)

/-- The functor `Mod(𝒪_X) ⥤ Mod(𝒪_{Λ X})` of the relocalization equivalence is additive. -/
instance relocalizeModulesEquivalence_functor_additive :
    (relocalizeModulesEquivalence B hT hS g X hX).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The inverse `Mod(𝒪_{Λ X}) ⥤ Mod(𝒪_X)` of the relocalization equivalence is additive. -/
instance relocalizeModulesEquivalence_inverse_additive :
    (relocalizeModulesEquivalence B hT hS g X hX).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

variable [HasDerivedCategory (Modules.{u, u} B T hT X hX)]
  [HasDerivedCategory (Modules.{u, u} B S hS ((OverShriek.relocalizePresheafFunctor g).obj X)
    (isAlgebraicSpace_relocalize' B hT hS g X hX))]

/-- **The relocalization of derived categories** `D(𝒪_X) ⥤ D(𝒪_{Λ X})`, for an algebraic space `X`
over `T` and the same space `Λ X` over `S`. -/
abbrev relocalizeDerivedFunctor :
    DerivedCategory (Modules.{u, u} B T hT X hX) ⥤
      DerivedCategory (Modules.{u, u} B S hS ((OverShriek.relocalizePresheafFunctor g).obj X)
        (isAlgebraicSpace_relocalize' B hT hS g X hX)) :=
  (relocalizeModulesEquivalence B hT hS g X hX).functor.mapDerivedCategory

/-- **The relocalization of derived categories is an equivalence.** -/
instance isEquivalence_relocalizeDerivedFunctor :
    (relocalizeDerivedFunctor B hT hS g X hX).IsEquivalence :=
  DCAG.Injectives.mapDerivedCategory_isEquivalence
    (relocalizeModulesEquivalence B hT hS g X hX).functor

/-- The relocalization of derived categories, as an equivalence. -/
abbrev relocalizeDerivedEquivalence :
    DerivedCategory (Modules.{u, u} B T hT X hX) ≌
      DerivedCategory (Modules.{u, u} B S hS ((OverShriek.relocalizePresheafFunctor g).obj X)
        (isAlgebraicSpace_relocalize' B hT hS g X hX)) :=
  (relocalizeDerivedFunctor B hT hS g X hX).asEquivalence

/-- The relocalization of a complex of modules is computed in each degree. -/
abbrev relocalizeDerivedFunctorFactors :
    DerivedCategory.Q ⋙ relocalizeDerivedFunctor B hT hS g X hX ≅
      (relocalizeModulesEquivalence B hT hS g X hX).functor.mapHomologicalComplex
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  (relocalizeModulesEquivalence B hT hS g X hX).functor.mapDerivedCategoryFactors

/-- The relocalization of a module in degree `n` is the relocalized module in degree `n`. -/
abbrev relocalizeDerivedFunctorSingleIso (n : ℤ) :
    DerivedCategory.singleFunctor _ n ⋙ relocalizeDerivedFunctor B hT hS g X hX ≅
      (relocalizeModulesEquivalence B hT hS g X hX).functor ⋙ DerivedCategory.singleFunctor _ n :=
  (relocalizeModulesEquivalence B hT hS g X hX).functor.mapDerivedCategorySingleFunctor n

end AlgebraicGeometry.Space

end
