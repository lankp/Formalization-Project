/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.CategoryTheory.Limits.Shapes.ZeroMorphisms

/-!
# Functors with zero values

A functor all of whose values are zero objects is an equivalence if and only if every object of its
source and of its target is zero.

## Main results

* `CategoryTheory.Functor.isEquivalence_iff_of_forall_isZero_obj`: the statement above.
-/

namespace CategoryTheory

open Limits ZeroObject

variable {C D : Type*} [Category* C] [Category* D]

/-- A functor all of whose values are zero objects is an equivalence if and only if every object of
the source and every object of the target is zero. -/
theorem Functor.isEquivalence_iff_of_forall_isZero_obj [HasZeroObject C] [HasZeroMorphisms C]
    (F : C ⥤ D) (hF : ∀ X, IsZero (F.obj X)) :
    F.IsEquivalence ↔ (∀ X : C, IsZero X) ∧ ∀ Y : D, IsZero Y := by
  refine ⟨fun _ ↦ ⟨fun X ↦ ?_, fun Y ↦ (hF _).of_iso (F.objObjPreimageIso Y).symm⟩, fun h ↦ ?_⟩
  · exact (IsZero.iff_id_eq_zero X).2 (F.map_injective ((hF X).eq_of_src _ _))
  · have : F.Faithful := ⟨fun {X _} _ _ _ ↦ (h.1 X).eq_of_src _ _⟩
    have : F.Full := ⟨fun {X _} _ ↦ ⟨0, (hF X).eq_of_src _ _⟩⟩
    have : F.EssSurj := ⟨fun Y ↦ ⟨0, ⟨(hF 0).iso (h.2 Y)⟩⟩⟩
    exact {}

end CategoryTheory
