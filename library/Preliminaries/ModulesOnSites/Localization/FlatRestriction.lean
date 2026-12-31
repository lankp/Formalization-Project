/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/Gate18b/FlatRestriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Preliminaries.ModulesOnSites.Localization.FlatRestrictionFreeModuleUniverse

/-!
# Restriction to an object preserves flatness, with one universe
-/

@[expose] public section

open CategoryTheory
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe u

namespace DCAG.SheafOfModules.FlatRestriction

variable (X : AlgebraicGeometry.RingedSite.{u, u, u}) (U : X.C)
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [(X.J.over U).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasWeakSheafify (X.J.over U) AddCommGrpCat.{u}]

/-- Restriction to an object of a ringed site preserves flatness, with one universe. -/
theorem isFlat_over (F : SheafOfModules.{u} (ringSheaf X.O))
    (hF : AlgebraicGeometry.SheafOfModules.IsFlat F) :
    AlgebraicGeometry.SheafOfModules.IsFlat (O := X.O.over U) (F.over U) :=
  FreeModuleUniverse.isFlat_over.{u, u, u, u} X U F hF

end DCAG.SheafOfModules.FlatRestriction
