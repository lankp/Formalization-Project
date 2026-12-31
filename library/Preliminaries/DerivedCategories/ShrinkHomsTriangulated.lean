/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ShrinkHomsTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Abelian.Transfer
public import Mathlib.CategoryTheory.Localization.Triangulated
public import Mathlib.CategoryTheory.Shift.Adjunction
public import Mathlib.CategoryTheory.Triangulated.Adjunction
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms

/-!
# Locally small triangulated categories

## Main results

* `CategoryTheory.Pretriangulated.exists_triangulatedEquivalence_of_locallySmall`: a pretriangulated
  category that is locally small in `w` is equivalent to one with morphisms in `Type w`, by functors
  that are triangulated in both directions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe w v u

namespace CategoryTheory.Pretriangulated

/-- A pretriangulated category `C` that is locally small in `w` is equivalent to a pretriangulated
category `D` with morphisms in `Type w`, by functors that are additive, compatible with the shifts
and triangulated in both directions. If `C` is triangulated, then so is `D`. -/
theorem exists_triangulatedEquivalence_of_locallySmall
    (C : Type u) [Category.{v} C] [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [LocallySmall.{w} C] :
    ∃ (D : Type u) (_ : Category.{w} D) (_ : Preadditive D) (_ : HasZeroObject D)
      (_ : HasShift D ℤ) (_ : ∀ n : ℤ, (shiftFunctor D n).Additive) (_ : Pretriangulated D)
      (e : C ≌ D) (_ : e.functor.Additive) (_ : e.inverse.Additive)
      (_ : e.functor.CommShift ℤ) (_ : e.inverse.CommShift ℤ)
      (_ : e.functor.IsTriangulated) (_ : e.inverse.IsTriangulated),
      IsTriangulated C → IsTriangulated D := by
  let : Category.{w} (ShrinkHoms C) := inferInstance
  let e := ShrinkHoms.equivalence.{w} C
  let W := MorphismProperty.isomorphisms C
  let := isomorphisms_hasLeftCalculusOfFractions C
  let := isomorphisms_isCompatibleWithShift C
  let := isomorphisms_isCompatibleWithTriangulation C
  let := Functor.IsLocalization.of_isEquivalence e.functor W le_rfl
  let := HasShift.localized e.functor W ℤ
  let := Functor.CommShift.localized e.functor W ℤ
  let : e.functor.Additive := ShrinkHoms.instAdditiveFunctor C
  let : e.inverse.Additive := e.toAdjunction.right_adjoint_additive
  let : HasZeroObject (ShrinkHoms C) :=
    ⟨⟨e.functor.obj 0, Functor.map_isZero e.functor (isZero_zero C)⟩⟩
  have hshift : ∀ n : ℤ, (shiftFunctor (ShrinkHoms C) n).Additive := fun n ↦ by
    rw [Localization.functor_additive_iff e.functor W]
    exact Functor.additive_of_iso (e.functor.commShiftIso n)
  let := Triangulated.Localization.pretriangulated e.functor W
  let : e.functor.IsTriangulated :=
    Triangulated.Localization.isTriangulated_functor e.functor W
  let := e.commShiftInverse ℤ
  let := e.commShift_of_functor ℤ
  let : e.inverse.IsTriangulated := e.toAdjunction.isTriangulated_rightAdjoint
  exact ⟨ShrinkHoms C, inferInstance, inferInstance, inferInstance, inferInstance, hshift,
    inferInstance, e, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, fun _ ↦ Triangulated.Localization.isTriangulated e.functor W⟩

end CategoryTheory.Pretriangulated

end
