/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Cotangent/CohomologyPresheaf/SiteSectionsComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.SectionsExact.Basic
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.InjectiveModulesAcyclic

/-!
# Cohomology over an object of a site and derived sections

## Main results

* `DCAG.Cohomology.SiteSections.nonempty_extFunctorObj_iso_rightDerived_sheafSections`: the functors
  `Ext` from the free abelian sheaf on `yoneda.obj U` are the right derived functors of the sections
  over `U`.
* `DCAG.Cohomology.SiteSections.cohomologyIsoRightDerivedSections`: an isomorphism of
  `Sheaf.H' F p U` with the derived functor of the sections over `U`.

## Implementation notes

The isomorphism is a choice; no compatibility in degree `0` is claimed. The groups `Ext` lie in the
universe of the morphisms of the site.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Cohomology.SiteSections

variable {C : Type u} [SmallCategory C] (J : GrothendieckTopology C)

/-- The functors `Ext` from the free abelian sheaf on `yoneda.obj U` are the right derived functors
of the sections over `U`. -/
theorem nonempty_extFunctorObj_iso_rightDerived_sheafSections [HasSheafify J Ab.{u}]
    [HasExt.{u} (Sheaf J Ab.{u})] [HasInjectiveResolutions (Sheaf J Ab.{u})]
    (U : C) (p : ℕ) :
    Nonempty (Abelian.extFunctorObj (ModuleComparison.freeSectionsSheaf J U) p ≅
      ((sheafSections J Ab.{u}).obj (op U)).rightDerived p) :=
  ModuleSheafCohomology.nonempty_extFunctorObj_iso_rightDerived
    ((sheafSections J Ab.{u}).obj (op U)) _
    (ModuleSheafCohomology.evaluationRepresentation J U) p

/-- An isomorphism of the cohomology `Sheaf.H' F p U` of an abelian sheaf over `U` with the value at
`F` of the right derived functor of the sections over `U`. -/
def cohomologyIsoRightDerivedSections [HasSheafify J Ab.{u}]
    [HasExt.{u} (Sheaf J Ab.{u})] [HasInjectiveResolutions (Sheaf J Ab.{u})]
    (F : Sheaf J Ab.{u}) (p : ℕ) (U : C) :
    Sheaf.H'.{u, u, u} F p U ≅ (((sheafSections J Ab.{u}).obj (op U)).rightDerived p).obj F :=
  (nonempty_extFunctorObj_iso_rightDerived_sheafSections J U p).some.app F

end DCAG.Cohomology.SiteSections
