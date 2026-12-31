/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/DerivedPushforwardCoproductQuasicoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.DerivedPushforwardInduction
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisRelative
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedEtalePullback
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.CoproductComparison
public import Preliminaries.DerivedCategories.DerivedCategory.Coproducts
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.Injectives.KInjective.FunctorialResolution
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.KFlat.FilteredColimitShifts
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Direct sums in the derived category of modules

## Main results

* `AlgebraicGeometry.Space.preservesColimitsOfShape_discrete_derivedCategoryQ_modules`: the functor
  from complexes of modules to the derived category commutes with direct sums.
* `AlgebraicGeometry.Space.hasCoproducts_derivedCategory_modules`: the derived category has direct
  sums.

## References

* [Stacks Project, Tag 07D9](https://stacks.math.columbia.edu/tag/07D9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] HasDerivedCategory.standard
attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The functor from complexes of modules on an algebraic space to the derived category commutes
with direct sums. -/
theorem preservesColimitsOfShape_discrete_derivedCategoryQ_modules (Y : AlgebraicSpaces B S hS)
    (J : Type u) :
    PreservesColimitsOfShape (Discrete J)
      (DerivedCategory.Q (C := Modules.{u, u} B S hS Y.1 Y.2)) :=
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  DerivedCategory.preservesColimitsOfShape_discrete_Q _ J

/-- The derived category of modules on an algebraic space has direct sums. -/
theorem hasCoproducts_derivedCategory_modules (Y : AlgebraicSpaces B S hS) :
    HasCoproducts.{u} (DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2)) := fun J => by
  have := isGrothendieckAbelian_modules B S hS Y.1 Y.2
  have := preservesColimitsOfShape_discrete_derivedCategoryQ_modules B S hS Y J
  refine ⟨fun F => ?_⟩
  let K : Discrete J ⥤ CochainComplex (Modules.{u, u} B S hS Y.1 Y.2) ℤ :=
    Discrete.functor fun j => DerivedCategory.Q.objPreimage (F.obj ⟨j⟩)
  exact hasColimit_of_iso (F := K ⋙ DerivedCategory.Q)
    (Discrete.natIso fun j => (DerivedCategory.Q.objObjPreimageIso (F.obj j)).symm)

end AlgebraicGeometry.Space

end
