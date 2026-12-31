/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HighTwistDevissage/FiniteSum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Additive functors and finite direct sums of zero objects

An additive functor which sends the summands of a finite direct sum to zero sends the sum to zero.

## Main results

* `isZero_biproduct`: a finite biproduct of zero objects is a zero object.
* `isZero_obj_biproduct`: an additive functor sends a finite biproduct of objects it sends to zero
  to a zero object.
* `isZero_obj_of_isBilimit`: an additive functor sends a finite direct sum, given by a bicone, of
  objects it sends to zero to a zero object.
-/

@[expose] public section

universe v v' u u'

namespace DCAG.HighTwistDevissage

open CategoryTheory CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C] {D : Type u'} [Category.{v'} D]
  [Preadditive D]

/-- A finite biproduct of zero objects is a zero object. -/
theorem isZero_biproduct {ι : Type} [Finite ι] (f : ι → C) [HasBiproduct f]
    (h : ∀ i, IsZero (f i)) : IsZero (⨁ f) := by
  have := Fintype.ofFinite ι
  rw [IsZero.iff_id_eq_zero, ← biproduct.total]
  exact Finset.sum_eq_zero fun i _ ↦ by
    rw [(h i).eq_zero_of_tgt (biproduct.π f i), zero_comp]

/-- An additive functor sends a finite biproduct of objects it sends to zero to a zero object. -/
theorem isZero_obj_biproduct (F : C ⥤ D) [F.Additive] {ι : Type} [Finite ι] (f : ι → C)
    [HasBiproduct f] [HasBiproduct fun i ↦ F.obj (f i)] (h : ∀ i, IsZero (F.obj (f i))) :
    IsZero (F.obj (⨁ f)) :=
  IsZero.of_iso (isZero_biproduct (fun i ↦ F.obj (f i)) h) (F.mapBiproduct f)

/-- An additive functor sends a finite direct sum, given by a bicone, of objects it sends to zero to
a zero object. -/
theorem isZero_obj_of_isBilimit (F : C ⥤ D) [F.Additive] {ι : Type} [Finite ι] {f : ι → C}
    {b : Bicone f} (hb : b.IsBilimit) (hD : HasBiproduct fun i ↦ F.obj (f i))
    (h : ∀ i, IsZero (F.obj (f i))) : IsZero (F.obj b.pt) :=
  have : HasBiproduct f := HasBiproduct.mk ⟨b, hb⟩
  IsZero.of_iso (isZero_obj_biproduct F f h) (F.mapIso (biproduct.uniqueUpToIso f hb))

end DCAG.HighTwistDevissage

end
