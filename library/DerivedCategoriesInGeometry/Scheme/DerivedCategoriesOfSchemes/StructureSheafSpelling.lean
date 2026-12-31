/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedQCoh/StructureSheafSpelling.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.FiniteFreeSummands

/-!
# The derived category of modules over the structure sheaf, in two notations

The categories `SheafOfModules X.ringCatSheaf` and `DCAG.StrictlyPerfect.OXMod X.toRingedSpace` of
modules on a scheme `X` are equal by definition, but instance search does not see it.

## Main definitions

* `DCAG.DerivedQCoh.hasDerivedCategoryOxMod`: a derived category for the first is one for the
  second.
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry

universe w u

namespace DCAG.DerivedQCoh

variable (X : Scheme.{u})

/-- A derived category for `SheafOfModules X.ringCatSheaf` is one for `OXMod X.toRingedSpace`. -/
@[instance_reducible]
def hasDerivedCategoryOxMod
    (h : HasDerivedCategory.{w} (SheafOfModules.{u} X.ringCatSheaf)) :
    HasDerivedCategory.{w} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace) := h

end DCAG.DerivedQCoh

end
