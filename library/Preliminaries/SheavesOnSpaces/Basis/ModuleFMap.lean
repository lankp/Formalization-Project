/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Basis/ModuleFMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Geometry.RingedSpace.Basic

/-!
# Sheaves of modules on a ringed space

## Main definitions

* `AlgebraicGeometry.RingedSpace.ModuleSheaf`: a presheaf of modules over the structure sheaf
  whose presheaf of abelian groups is a sheaf.

## References

* [Stacks Project, Tag 009W](https://stacks.math.columbia.edu/tag/009W)
-/

@[expose] public section

open CategoryTheory TopologicalSpace Opposite TopCat

universe u

namespace AlgebraicGeometry.RingedSpace

/-- The structure sheaf of a ringed space, as a presheaf of rings. -/
def presheafRing (X : RingedSpace.{u, u}) : TopCat.Presheaf RingCat.{u} X.carrier :=
  X.presheaf ⋙ (CategoryTheory.forget₂ CommRingCat.{u} RingCat.{u})

/-- A sheaf of modules on a ringed space: a presheaf of modules over the structure sheaf whose
presheaf of abelian groups is a sheaf. -/
structure ModuleSheaf (X : RingedSpace.{u, u}) where
  /-- The presheaf of modules. -/
  toPresheaf : PresheafOfModules.{u} X.presheafRing
  /-- Its presheaf of abelian groups is a sheaf. -/
  isSheaf : TopCat.Presheaf.IsSheaf (X := X.carrier) toPresheaf.presheaf

end AlgebraicGeometry.RingedSpace
