/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InvertibleObjectFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Monoidal.InvertibleObject
public import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Images of invertible objects

Let `F : C ⥤ D` be a functor between monoidal categories and let `X` be an invertible object of `C`
with inverse `X'`. If there are isomorphisms `𝟙_ D ≅ F (𝟙_ C)`, `F X ⊗ F X' ≅ F (X ⊗ X')` and
`F X' ⊗ F X ≅ F (X' ⊗ X)`, then `F X` is invertible.

## Main definitions

* `CategoryTheory.MonoidalCategory.HasInverse.mapOfIsos`: the inverse `F X'` of `F X`

## Main results

* `CategoryTheory.MonoidalCategory.IsInvertible.mapOfIsos`: `F X` is invertible

## References

* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

namespace CategoryTheory.MonoidalCategory

variable {C D : Type*} [Category C] [Category D] [MonoidalCategory C] [MonoidalCategory D]

/-- The inverse `F h.inv` of `F X`, for an inverse `h` of `X` and isomorphisms `𝟙_ D ≅ F (𝟙_ C)`,
`F X ⊗ F h.inv ≅ F (X ⊗ h.inv)` and `F h.inv ⊗ F X ≅ F (h.inv ⊗ X)`. -/
def HasInverse.mapOfIsos (F : C ⥤ D) {X : C} (h : HasInverse X)
    (εIso : 𝟙_ D ≅ F.obj (𝟙_ C))
    (μLeft : F.obj X ⊗ F.obj h.inv ≅ F.obj (X ⊗ h.inv))
    (μRight : F.obj h.inv ⊗ F.obj X ≅ F.obj (h.inv ⊗ X)) :
    HasInverse (F.obj X) where
  inv := F.obj h.inv
  isoLeft := μLeft ≪≫ F.mapIso h.isoLeft ≪≫ εIso.symm
  isoRight := μRight ≪≫ F.mapIso h.isoRight ≪≫ εIso.symm

/-- Let `X` be invertible with inverse `X'`. If there are isomorphisms `𝟙_ D ≅ F (𝟙_ C)`,
`F X ⊗ F X' ≅ F (X ⊗ X')` and `F X' ⊗ F X ≅ F (X' ⊗ X)`, then `F X` is invertible. -/
theorem IsInvertible.mapOfIsos (F : C ⥤ D) {X : C} (h : IsInvertible X)
    (εIso : 𝟙_ D ≅ F.obj (𝟙_ C))
    (μLeft : ∀ Z : C, F.obj X ⊗ F.obj Z ≅ F.obj (X ⊗ Z))
    (μRight : ∀ Z : C, F.obj Z ⊗ F.obj X ≅ F.obj (Z ⊗ X)) :
    IsInvertible (F.obj X) :=
  let ⟨h⟩ := h
  ⟨h.mapOfIsos F εIso (μLeft h.inv) (μRight h.inv)⟩

/-- Let `X` be invertible. If there are isomorphisms `𝟙_ D ≅ F (𝟙_ C)` and `F X ⊗ F Y ≅ F (X ⊗ Y)`
for all `X` and `Y`, then `F X` is invertible. -/
theorem IsInvertible.mapOfTensorIsos (F : C ⥤ D) {X : C} (h : IsInvertible X)
    (εIso : 𝟙_ D ≅ F.obj (𝟙_ C))
    (μ : ∀ Y Z : C, F.obj Y ⊗ F.obj Z ≅ F.obj (Y ⊗ Z)) :
    IsInvertible (F.obj X) :=
  h.mapOfIsos F εIso (fun Z ↦ μ X Z) (fun Z ↦ μ Z X)

end CategoryTheory.MonoidalCategory

end
