/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ZeroRetract.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects
public import Mathlib.CategoryTheory.ObjectProperty.Retract

/-!
# Retracts

## Main results

* `CategoryTheory.Limits.IsZero.of_retract`: a retract of a zero object is a zero object.
* `CategoryTheory.ObjectProperty.isStableUnderRetracts_inverseImage`: the inverse image under a
  functor of a property stable under retracts is stable under retracts.
-/

@[expose] public section

universe v u

namespace CategoryTheory.Limits

/-- A retract of a zero object is a zero object. -/
lemma IsZero.of_retract {C : Type u} [Category.{v} C] {X Y : C} (hX : IsZero X)
    (r : Retract Y X) : IsZero Y :=
  hX.of_iso ⟨r.i, r.r, r.retract, hX.eq_of_src _ _⟩

end CategoryTheory.Limits

namespace CategoryTheory.ObjectProperty

/-- The inverse image under a functor of a property stable under retracts is stable under
retracts. -/
lemma isStableUnderRetracts_inverseImage {C D : Type*} [Category* C] [Category* D]
    (Q : ObjectProperty D) [Q.IsStableUnderRetracts] (F : C ⥤ D) :
    (Q.inverseImage F).IsStableUnderRetracts where
  of_retract h hY := Q.prop_of_retract (h.map F) hY

end CategoryTheory.ObjectProperty
