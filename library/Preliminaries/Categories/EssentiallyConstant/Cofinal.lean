/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/EssentiallyConstant/Cofinal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.CategoryTheory.Limits.Final
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Cofinal functors between filtered categories

Let `H : I ⥤ J` be a cofinal functor between filtered categories. Two morphisms `d ⟶ H(c₁)` and
`d ⟶ H(c₂)` become equal in `H(c)` for an object `c` of `I` with morphisms from `c₁` and `c₂`, and
morphisms of `J` between objects in the image of `H` lift to `I` after composition with a further
morphism.

## Main results

* `CategoryTheory.Functor.Final.exists_comp_map_eq_comp_map`: morphisms to `H(c₁)` and `H(c₂)`
  become equal
* `CategoryTheory.Functor.Final.exists_lift_cospan`: morphisms lift to `I`

## References

* [Stacks Project, Tag 0A1S](https://stacks.math.columbia.edu/tag/0A1S)
-/

@[expose] public section

namespace CategoryTheory.Functor.Final

/-- Let `H : I ⥤ J` be a cofinal functor between filtered categories. For `k₁ : d ⟶ H(c₁)` and
`k₂ : d ⟶ H(c₂)` there are an object `c` and morphisms `p₁ : c₁ ⟶ c` and `p₂ : c₂ ⟶ c` with
`k₁ ≫ H(p₁) = k₂ ≫ H(p₂)`. -/
@[sga "4 V 8.1.6" "special case"]
theorem exists_comp_map_eq_comp_map {I : Type*} [Category I] {J : Type*} [Category J]
    [IsFiltered I] (H : I ⥤ J) [H.Final] (d : J) (c₁ c₂ : I)
    (k₁ : d ⟶ H.obj c₁) (k₂ : d ⟶ H.obj c₂) :
    ∃ (c : I) (p₁ : c₁ ⟶ c) (p₂ : c₂ ⟶ c), k₁ ≫ H.map p₁ = k₂ ≫ H.map p₂ := by
  have : IsFiltered (StructuredArrow d H) :=
    (Functor.final_iff_isFiltered_structuredArrow H).mp ‹H.Final› d
  let A : StructuredArrow d H := .mk k₁
  let B : StructuredArrow d H := .mk k₂
  exact ⟨(IsFiltered.max A B).right, (IsFiltered.leftToMax A B).right,
    (IsFiltered.rightToMax A B).right,
    (StructuredArrow.w (IsFiltered.leftToMax A B)).trans
      (StructuredArrow.w (IsFiltered.rightToMax A B)).symm⟩

/-- Let `H : I ⥤ J` be a cofinal functor between filtered categories. For `uJ : H(j) ⟶ kJ`,
`vJ : i₀ ⟶ kJ` and `t : i₀ ⟶ H(i₀')` there are an object `c` and morphisms `u : j ⟶ c`,
`v : i₀' ⟶ c` and `z : kJ ⟶ H(c)` with `H(u) = uJ ≫ z` and `t ≫ H(v) = vJ ≫ z`. -/
theorem exists_lift_cospan {I : Type*} [Category I] {J : Type*} [Category J]
    [IsFiltered I] [IsFiltered J] (H : I ⥤ J) [H.Final] {j i₀' : I} {i₀ kJ : J}
    (t : i₀ ⟶ H.obj i₀') (uJ : H.obj j ⟶ kJ) (vJ : i₀ ⟶ kJ) :
    ∃ (c : I) (u : j ⟶ c) (v : i₀' ⟶ c) (z : kJ ⟶ H.obj c),
      H.map u = uJ ≫ z ∧ t ≫ H.map v = vJ ≫ z := by
  set w : kJ ⟶ H.obj (Functor.Final.lift H kJ) := Functor.Final.homToLift H kJ
  obtain ⟨c₁, u₁, h₁, hu₁⟩ :=
    exists_comp_map_eq_comp_map H (H.obj j) j (Functor.Final.lift H kJ) (𝟙 _) (uJ ≫ w)
  obtain ⟨c₂, s₁, s₂, hs⟩ :=
    exists_comp_map_eq_comp_map H i₀ i₀' c₁ t (vJ ≫ w ≫ H.map h₁)
  refine ⟨c₂, u₁ ≫ s₂, s₁, w ≫ H.map h₁ ≫ H.map s₂, ?_, ?_⟩
  · rw [H.map_comp, show H.map u₁ = uJ ≫ w ≫ H.map h₁ by simpa using hu₁]
    simp
  · rw [hs]
    simp

end CategoryTheory.Functor.Final
