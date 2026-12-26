/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Functors between categories whose objects are zero

A functor between categories all of whose objects are zero is an equivalence.

## Main results

* `CategoryTheory.Functor.isEquivalence_of_forall_isZero`.
-/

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

end CategoryTheory
