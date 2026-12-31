/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/ObjectProperty/OrthogonalClosure.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.OrthogonalLimits
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Closure properties of the orthogonals of a property of objects

The left and the right orthogonal of a property `P` of objects,
`CategoryTheory.ObjectProperty.leftOrthogonal` and `CategoryTheory.ObjectProperty.rightOrthogonal`,
are stable under retracts. -/

@[expose] public section

universe v u

namespace CategoryTheory.ObjectProperty

open Category Limits

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] (P : ObjectProperty C)

/-- The right orthogonal of a property of objects is stable under retracts. -/
instance rightOrthogonal.instIsStableUnderRetracts :
    P.rightOrthogonal.IsStableUnderRetracts where
  of_retract {Y Y'} h hY' X f hX := by
    have hf : (f ≫ h.i) ≫ h.r = f := by rw [assoc, h.retract, comp_id]
    rw [← hf, hY' (f ≫ h.i) hX, zero_comp]

/-- The left orthogonal of a property of objects is stable under retracts. -/
instance leftOrthogonal.instIsStableUnderRetracts :
    P.leftOrthogonal.IsStableUnderRetracts where
  of_retract {X X'} h hX' Y f hY := by
    have hf : h.i ≫ h.r ≫ f = f := by rw [← assoc, h.retract, id_comp]
    rw [← hf, hX' (h.r ≫ f) hY, comp_zero]

variable {P}

end CategoryTheory.ObjectProperty
