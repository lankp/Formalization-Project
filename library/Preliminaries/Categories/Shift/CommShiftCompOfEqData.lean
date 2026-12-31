/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Shift/CommShiftCompOfEqData.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift

/-!
# Composing transformations that commute with the shift
-/

@[expose] public section

namespace CategoryTheory

namespace NatTrans

/-- Two transformations that commute with the shift compose to one, also when the commutation
isomorphisms of the middle functor are given in two equal forms. -/
theorem commShift_comp_of_eq_data {C D : Type*} [Category* C] [Category* D]
    {M : Type*} [AddMonoid M] [HasShift C M] [HasShift D M] {F₁ F₂ F₃ : C ⥤ D}
    {dF₁ : F₁.CommShift M} {d d' : F₂.CommShift M} {dF₃ : F₃.CommShift M}
    (τ : F₁ ⟶ F₂) (σ : F₂ ⟶ F₃)
    (hτ : @NatTrans.CommShift _ _ _ _ F₁ F₂ τ M _ _ _ dF₁ d)
    (hσ : @NatTrans.CommShift _ _ _ _ F₂ F₃ σ M _ _ _ d' dF₃)
    (hd : d = d' := by rfl) :
    @NatTrans.CommShift _ _ _ _ F₁ F₃ (τ ≫ σ) M _ _ _ dF₁ dF₃ := by
  subst hd
  let := dF₁
  let := d
  let := dF₃
  have := hτ
  have := hσ
  infer_instance

end NatTrans

end CategoryTheory
