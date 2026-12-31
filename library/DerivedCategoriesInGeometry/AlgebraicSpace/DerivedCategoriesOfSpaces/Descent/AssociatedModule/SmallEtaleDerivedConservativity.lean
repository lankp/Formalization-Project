/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleDerivedConservativity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOnSites.DerivedSections.SheafificationOfTheCohomologyPresheaf
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteKernel
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Rlim
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorCoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleExactAssociatedModule
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleFiniteType
public import SchemeTheory.Descent.UniversallyInjective.Exactness
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic

/-!
# The functor `ε^*` on the derived category of `𝒪_S`-modules

Let `ε` be the morphism from the small étale site of a scheme `S` to its small Zariski site.  The
exact functor `ε^*` from `𝒪_S`-modules to modules on the small étale site induces a functor on
derived categories, which commutes with cohomology sheaves.  It reflects monomorphisms.

## Main definitions

* `AlgebraicGeometry.SmallEtale.associatedModuleDerivedHomologyIso`: `Hⁿ(ε^*E) ≅ ε^*(Hⁿ E)`

## Main results

* `AlgebraicGeometry.SmallEtale.reflectsMonomorphisms_associatedModule`

## References

* [Stacks Project, Tag 08H8](https://stacks.math.columbia.edu/tag/08H8)
* [Stacks Project, Tag 08HE](https://stacks.math.columbia.edu/tag/08HE)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w w' u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### `ε^*` reflects monomorphisms and isomorphisms of `𝒪_S`-modules -/

/-- The functor `ε^*` from `𝒪_S`-modules to modules on the small étale site of `S` reflects
monomorphisms. -/
theorem reflectsMonomorphisms_associatedModule :
    (associatedModuleOfSheaf B S hS).ReflectsMonomorphisms :=
  Functor.reflectsMonomorphisms_of_preservesFiniteLimits_of_reflectsZeroObjects
    (associatedModuleOfSheaf B S hS) fun F ↦ isZero_of_isZero_associatedModule B S hS F

section Derived

variable [HasDerivedCategory.{w} (SheafOfModules.{u} S.ringCatSheaf)]
  [HasDerivedCategory.{w'} (SheafOfModules.{u} (structureSheaf B S hS))]

/-! ### `Hⁿ` commutes with `ε^*` on derived categories -/

/-- For `E` in `D(𝒪_S)` there is an isomorphism `Hⁿ(ε^*E) ≅ ε^*(Hⁿ E)`, natural in `E`. -/
def associatedModuleDerivedHomologyIso (n : ℤ) :
    (associatedModuleOfSheaf B S hS).mapDerivedCategory ⋙
        DerivedCategory.homologyFunctor (SheafOfModules.{u} (structureSheaf B S hS)) n ≅
      DerivedCategory.homologyFunctor (SheafOfModules.{u} S.ringCatSheaf) n ⋙
        associatedModuleOfSheaf B S hS :=
  (associatedModuleOfSheaf B S hS).mapDerivedCategoryHomologyIso n

end Derived

end AlgebraicGeometry.SmallEtale
