/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafOfModulesEnoughInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.SheafOfModules
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Enough injectives in the category of modules on a scheme

The modules on a scheme form a Grothendieck abelian category, which therefore has enough injectives.
The instance is given for the two forms `X.ringCatSheaf` and `structureSheafRing X.toRingedSpace` of
the structure sheaf of rings.
-/

@[expose] public section

open CategoryTheory

namespace DCAG.Cohomology

universe u

/-- The category of modules on a scheme has enough injectives. -/
instance enoughInjectives_sheafOfModules_ringCatSheaf (X : AlgebraicGeometry.Scheme.{u}) :
    EnoughInjectives (SheafOfModules.{u} X.ringCatSheaf) :=
  IsGrothendieckAbelian.enoughInjectives

/-- The category of modules on a scheme has enough injectives, for the structure sheaf of the
underlying ringed space. -/
instance enoughInjectives_sheafOfModules_structureSheafRing
    (X : AlgebraicGeometry.Scheme.{u}) :
    EnoughInjectives (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) :=
  enoughInjectives_sheafOfModules_ringCatSheaf X

end DCAG.Cohomology
