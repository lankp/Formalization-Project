/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/
DerivedGlobalSectionsAtATerminalObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.RightDerivedOfAnIsomorphicFunctor
public import Preliminaries.CohomologyOnSites.InternalHom.GlobalSectionsAtATerminalObject
public import Preliminaries.CohomologyOnSites.DerivedSections.DerivedGlobalSectionsOfModules

/-!
# Derived global sections on a ringed site with a terminal object

Let `(C, O)` be a ringed site and `T` a terminal object of `C`. The global sections of a sheaf of
`O`-modules are its sections over `T`, and `RΓ(C, -)` is the right derived functor of the sections
over `T`.

## Main definitions

* `AlgebraicGeometry.RingedSite.moduleSectionsAt`: the functor of sections over an object.
* `AlgebraicGeometry.RingedSite.moduleGlobalSectionsAtTerminalIso`: the isomorphism
  `Γ(C, -) ≅ Γ(T, -)`.
* `AlgebraicGeometry.RingedSite.derivedModuleGlobalSectionsAtTerminalIso`: the isomorphism
  `RΓ(C, -) ≅ RΓ(T, -)`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.ModuleSections (moduleGlobalSections derivedModuleGlobalSections
  derivedModuleGlobalSectionsUnit)
open DCAG.DerivedFunctorTransport
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

attribute [local instance] HasDerivedCategory.standard

namespace AlgebraicGeometry.RingedSite

variable (Y : RingedSite.{u, u, u}) {T : Y.C} (hT : IsTerminal T)

/-- The functor of sections over `U` of sheaves of modules, with values in abelian groups. -/
abbrev moduleSectionsAt (U : Y.C) : SheafOfModules.{u} (ringSheaf Y.O) ⥤ AddCommGrpCat.{u} :=
  SheafOfModules.toSheaf (ringSheaf Y.O) ⋙ (sheafSections Y.J AddCommGrpCat.{u}).obj (op U)

/-- The functor of sections over `U` of sheaves of abelian groups is additive. -/
instance sheafSections_additive (U : Y.C) :
    ((sheafSections Y.J AddCommGrpCat.{u}).obj (op U)).Additive where
  map_add := rfl

/-- The functor `moduleSectionsAt` is additive. -/
instance moduleSectionsAt_additive (U : Y.C) : (moduleSectionsAt Y U).Additive :=
  inferInstanceAs ((SheafOfModules.toSheaf (ringSheaf Y.O) ⋙
    (sheafSections Y.J AddCommGrpCat.{u}).obj (op U)).Additive)

/-- The functor of global sections of sheaves of modules is additive. -/
instance moduleGlobalSections_additive : (moduleGlobalSections Y).Additive :=
  inferInstanceAs ((SheafOfModules.toSheaf (ringSheaf Y.O) ⋙
    abelianGlobalSectionsFunctor Y).Additive)

/-- If `T` is a terminal object, then the global sections of a sheaf of modules are its sections
over `T`. -/
def moduleGlobalSectionsAtTerminalIso :
    moduleGlobalSections Y ≅ moduleSectionsAt Y T :=
  Functor.isoWhiskerLeft (SheafOfModules.toSheaf (ringSheaf Y.O))
    (globalSectionsAtTerminalIso Y hT)

/-- If `T` is a terminal object, then `RΓ(C, -)` is the right derived functor of the sections over
`T`. -/
def derivedModuleGlobalSectionsAtTerminalIso :
    derivedModuleGlobalSections Y ≅
      ((moduleSectionsAt Y T).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
          (HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ)) := by
  let W := HomotopyCategory.quasiIso (SheafOfModules.{u} (ringSheaf Y.O)) (ComplexShape.up ℤ)
  let eHot := Functor.isoWhiskerRight
    (mapHomotopyCategoryIso (moduleGlobalSectionsAtTerminalIso Y hT) (ComplexShape.up ℤ))
    DerivedCategory.Qh
  have : (derivedModuleGlobalSections Y).IsRightDerivedFunctor
      (eHot.inv ≫ derivedModuleGlobalSectionsUnit Y) W :=
    isRightDerivedFunctor_of_natIso _ eHot _
  exact Functor.rightDerivedUnique _ _ (eHot.inv ≫ derivedModuleGlobalSectionsUnit Y)
    (((moduleSectionsAt Y T).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      DerivedCategory.Qh).totalRightDerivedUnit DerivedCategory.Qh W) W

end AlgebraicGeometry.RingedSite

end
