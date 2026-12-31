/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InvertibleObjectShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Shift.CommShift
public import Preliminaries.Categories.Monoidal.InvertibleObject

/-!
# Shifts of invertible objects

Let `C` be a monoidal category with a shift by an additive group `M` such that the functors `X ⊗ -`
and `- ⊗ Y` commute with the shift. Then opposite shifts of two tensor factors cancel. So if `X` is
invertible with inverse `X'`, then `X⟦n⟧` is invertible with inverse `X'⟦-n⟧`.

## Main definitions

* `CategoryTheory.MonoidalCategory.shiftTensorIso`: `(X⟦n⟧) ⊗ Y ≅ (X ⊗ Y)⟦n⟧`
* `CategoryTheory.MonoidalCategory.tensorShiftIso`: `X ⊗ (Y⟦n⟧) ≅ (X ⊗ Y)⟦n⟧`
* `CategoryTheory.MonoidalCategory.shiftNegTensorShiftIso`: `(X⟦-n⟧) ⊗ (Y⟦n⟧) ≅ X ⊗ Y`

## References

* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C : Type*} [Category C] [MonoidalCategory C]
  {M : Type*} [AddGroup M] [HasShift C M]

section Iso

variable [∀ X : C, (tensorLeft X).CommShift M] [∀ Y : C, (tensorRight Y).CommShift M]

/-- Shifting the left tensor factor: `(X⟦n⟧) ⊗ Y ≅ (X ⊗ Y)⟦n⟧`, the component at `X` of the
commutation of `- ⊗ Y` with the shift by `n`. -/
def shiftTensorIso (X Y : C) (n : M) : (X⟦n⟧) ⊗ Y ≅ (X ⊗ Y)⟦n⟧ :=
  ((tensorRight Y).commShiftIso n).app X

/-- Shifting the right tensor factor: `X ⊗ (Y⟦n⟧) ≅ (X ⊗ Y)⟦n⟧`, the component at `Y` of the
commutation of `X ⊗ -` with the shift by `n`. -/
def tensorShiftIso (X Y : C) (n : M) : X ⊗ (Y⟦n⟧) ≅ (X ⊗ Y)⟦n⟧ :=
  ((tensorLeft X).commShiftIso n).app Y

/-- Opposite shifts of the two tensor factors cancel: `(X⟦-n⟧) ⊗ (Y⟦n⟧) ≅ X ⊗ Y`. -/
def shiftNegTensorShiftIso (X Y : C) (n : M) : (X⟦-n⟧) ⊗ (Y⟦n⟧) ≅ X ⊗ Y :=
  tensorShiftIso (X⟦-n⟧) Y n ≪≫
    (shiftFunctor C n).mapIso (shiftTensorIso X Y (-n)) ≪≫
      (shiftFunctorCompIsoId C (-n) n (by simp)).app (X ⊗ Y)

end Iso

end CategoryTheory.MonoidalCategory

end
