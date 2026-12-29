/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Equivalence
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Functors between categories whose objects are zero

A functor between categories all of whose objects are zero is an equivalence.  A functor all of
whose values are zero objects is an equivalence only in this case.

## Main results

* `CategoryTheory.Functor.isEquivalence_of_forall_isZero`: the first statement.
* `CategoryTheory.Functor.isEquivalence_iff_of_forall_isZero_obj`: the second statement.
-/

public section

namespace CategoryTheory

open Limits

open ZeroObject in
/-- A functor between categories all of whose objects are zero is an equivalence. -/
theorem Functor.isEquivalence_of_forall_isZero {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] (F : C ⥤ D) (hC : ∀ X : C, IsZero X) (hD : ∀ Y : D, IsZero Y) :
    F.IsEquivalence where
  faithful := ⟨fun _ ↦ (hC _).eq_of_src _ _⟩
  full := ⟨fun _ ↦ ⟨(hC _).to_ _, (hD _).eq_of_src _ _⟩⟩
  essSurj := ⟨fun _ ↦ ⟨0, ⟨(hD _).iso (hD _)⟩⟩⟩

/-- A functor all of whose values are zero objects is an equivalence if and only if every object of
the source and every object of the target is zero. -/
theorem Functor.isEquivalence_iff_of_forall_isZero_obj {C D : Type*} [Category* C] [Category* D]
    [HasZeroObject C] (F : C ⥤ D) (hF : ∀ X, IsZero (F.obj X)) :
    F.IsEquivalence ↔ (∀ X : C, IsZero X) ∧ ∀ Y : D, IsZero Y :=
  ⟨fun _ ↦ ⟨fun X ↦ .of_full_of_faithful_of_isZero F X (hF X),
    fun Y ↦ (hF _).of_iso (F.objObjPreimageIso Y).symm⟩,
    fun h ↦ F.isEquivalence_of_forall_isZero h.1 h.2⟩

end CategoryTheory
