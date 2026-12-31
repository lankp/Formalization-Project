/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Presheaf/RingPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Ring.Basic

/-!
# The presheaf of rings of a presheaf of commutative rings

## Main definitions

* `DCAG.ringPresheaf`: the composition of a presheaf of commutative rings with the forgetful functor
  to rings.
-/

@[expose] public section

open CategoryTheory

universe v u w

namespace DCAG

variable {C : Type u} [Category.{v} C]

/-- The underlying presheaf of rings of a presheaf of commutative rings. -/
abbrev ringPresheaf (O : Cᵒᵖ ⥤ CommRingCat.{w}) : Cᵒᵖ ⥤ RingCat.{w} :=
  O ⋙ forget₂ CommRingCat RingCat

end DCAG

namespace DCAG.PresheafOfRings

/-! `DCAG.PresheafOfRings.ringPresheaf` is an alias of `DCAG.ringPresheaf`. -/
export _root_.DCAG (ringPresheaf)

end DCAG.PresheafOfRings

namespace AlgebraicGeometry.SheafOfModules

/-! `AlgebraicGeometry.SheafOfModules.ringPresheaf` is an alias of `DCAG.ringPresheaf`. -/
export DCAG (ringPresheaf)

end AlgebraicGeometry.SheafOfModules
