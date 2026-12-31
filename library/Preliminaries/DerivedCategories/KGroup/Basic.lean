/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/KGroup/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.DerivedCategories.KGroup.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Classes of objects in the zeroth `K`-group of a pretriangulated category

## Main definitions

* `CategoryTheory.Pretriangulated.K0.cls`: the class `[X]` of an object `X` in `K₀(C)`.

## Main results

* `CategoryTheory.Pretriangulated.K0.cls_eq_add_of_distinguished`: `[Y] = [X] + [Z]` for a
  distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`.
* `CategoryTheory.Pretriangulated.K0.cls_eq_of_iso`: isomorphic objects have the same class.

## References

* [Stacks Project, Tag 0FCN](https://stacks.math.columbia.edu/tag/0FCN)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

namespace CategoryTheory.Pretriangulated.K0

universe v u

variable {C : Type u} [Category.{v} C] [HasZeroObject C] [HasShift C ℤ]
  [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- The class `[X]` of an object `X` of `C` in `K₀(C)`. -/
def cls (X : C) : K0 C := QuotientAddGroup.mk (FreeAbelianGroup.of X)

/-- `[Y] - [X] - [Z] = 0` in `K₀(C)` for a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`. -/
theorem cls_rel (T : Triangle C) (hT : T ∈ distTriang C) :
    cls T.obj₂ - cls T.obj₁ - cls T.obj₃ = 0 := by
  simp only [cls, ← QuotientAddGroup.mk_sub]
  exact (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.subset_closure ⟨T, hT, rfl⟩)

/-- `[Y] = [X] + [Z]` in `K₀(C)` for a distinguished triangle `X ⟶ Y ⟶ Z ⟶ X⟦1⟧`. -/
@[sga "6 0 3.1" "partial"]
theorem cls_eq_add_of_distinguished {T : Triangle C} (hT : T ∈ distTriang C) :
    cls T.obj₂ = cls T.obj₁ + cls T.obj₃ := by
  have h := cls_rel T hT
  rwa [sub_sub, sub_eq_zero] at h

/-- The class of the zero object is `0`. -/
@[simp] theorem cls_zero : cls (0 : C) = 0 :=
  left_eq_add.mp (cls_eq_add_of_distinguished (contractible_distinguished (0 : C)))

/-- Isomorphic objects have the same class in `K₀(C)`. -/
theorem cls_eq_of_iso {Y Z : C} (e : Y ≅ Z) : cls Y = cls Z := by
  have h := cls_eq_add_of_distinguished (T := Triangle.mk e.hom (0 : Z ⟶ 0) 0)
    ((Triangle.distinguished_iff_of_isZero₃ _ (isZero_zero C)).2 (by dsimp; infer_instance))
  simpa using h.symm

end CategoryTheory.Pretriangulated.K0

end
