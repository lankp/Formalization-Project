/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedAcyclic/GlobalSectionsOfTheRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.GlobalSections
public import Preliminaries.CohomologyOfSheaves.HomComplexAndStrictPerfection.InternalHomComplex
public import Preliminaries.CohomologyOnSites.DerivedSections.DerivedGlobalSectionsAtATerminalObject
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.HomologicalAlgebra.Homology.QuasiIso
public import Preliminaries.SitesAndSheaves.GlobalSections

/-!
# Derived global sections of a scheme and of its ringed site

Let `X` be a scheme. The derived global sections functor of the ringed site of opens of `X`, with
values in `D(Ab)`, is `RΓ : D(𝒪_X) ⥤ D(Γ(X, 𝒪_X))` followed by the forgetful functor.

## Main definitions

* `AlgebraicGeometry.derivedModuleGlobalSectionsIso`: this isomorphism.

## Main results

* `AlgebraicGeometry.isZero_homology_derivedModuleGlobalSections_iff`: the hypercohomology groups of
  the two functors vanish simultaneously.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Cohomology (sectionsFunctor)
open DCAG.Cohomology.ModuleSections (derivedModuleGlobalSections)
open DCAG.Cohomology.SiteCohomologyPresheaf (totalRightDerivedMapDerivedCategoryIso)
open DCAG.PseudoCoherence (mapDerivedCategoryCompHomologyFunctorIso)

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

variable (X : Scheme.{u})

variable (RΓ : DerivedCategory X.Modules ⥤ DerivedCategory (ModuleCat.{u} Γ(X, ⊤)))
  (α : (sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ RΓ)
  [RΓ.IsRightDerivedFunctor α (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))]

include α in
/-- The derived global sections of the ringed site of opens of `X` are `RΓ` with the module
structure forgotten. -/
def derivedModuleGlobalSectionsIso :
    derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf) ≅
      RΓ ⋙ (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).mapDerivedCategory :=
  RingedSite.derivedModuleGlobalSectionsAtTerminalIso
      (DCAG.SheafOfModules.ringedSite X.sheaf) isTerminalTop ≪≫
    (totalRightDerivedMapDerivedCategoryIso (sectionsFunctor X ⊤)
      (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u})).symm ≪≫
    Functor.isoWhiskerRight (Functor.rightDerivedUnique RΓ
      (((sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
          (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))
      α
      (((sectionsFunctor X ⊤).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh
          (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ)))
      (HomotopyCategory.quasiIso X.Modules (ComplexShape.up ℤ))).symm
      (forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}).mapDerivedCategory

include α in
/-- A hypercohomology group of the ringed site of opens of `X` vanishes if and only if the
corresponding group of `RΓ` does. -/
theorem isZero_homology_derivedModuleGlobalSections_iff (Z : DerivedCategory X.Modules) (n : ℤ) :
    IsZero ((DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
        ((derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf)).obj Z)) ↔
      IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) n).obj (RΓ.obj Z)) := by
  let T := forget₂ (ModuleCat.{u} Γ(X, ⊤)) AddCommGrpCat.{u}
  let e : (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).obj
      ((derivedModuleGlobalSections (DCAG.SheafOfModules.ringedSite X.sheaf)).obj Z) ≅
      T.obj ((DerivedCategory.homologyFunctor (ModuleCat.{u} Γ(X, ⊤)) n).obj (RΓ.obj Z)) :=
    (DerivedCategory.homologyFunctor AddCommGrpCat.{u} n).mapIso
        ((derivedModuleGlobalSectionsIso X RΓ α).app Z) ≪≫
      (mapDerivedCategoryCompHomologyFunctorIso T n).app (RΓ.obj Z)
  constructor
  · intro h
    exact isZero_of_isZero_forget₂ _ (h.of_iso e.symm)
  · intro h
    exact IsZero.of_iso
      (AddCommGrpCat.isZero_iff_subsingleton.mpr (ModuleCat.isZero_iff_subsingleton.mp h)) e

end AlgebraicGeometry
