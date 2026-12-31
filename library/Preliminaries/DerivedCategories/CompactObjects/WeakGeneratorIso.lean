/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/CompactObjects/RightAdjointCoproducts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules and docstrings.
-/
module

public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Analysis.Normed.Ring.Lemmas
public import Mathlib.Basic.Finite.Sum
public import Mathlib.CategoryTheory.Localization.FiniteProducts
public import Preliminaries.DerivedCategories.CompactObjects.CellStructure

/-!
# Isomorphisms are detected by the shifts of a weak generator

## Main results

* `CategoryTheory.Pretriangulated.isIso_of_generator_hom_bijective`: a morphism that is bijective on
  the maps from every shift of a weak generator is an isomorphism.
-/

public section

open CategoryTheory CategoryTheory.Limits

universe v u

namespace CategoryTheory.Pretriangulated

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- Let `G` be a weak generator of a pretriangulated category. A morphism `X ⟶ Y` for which
`Hom(G⟦n⟧, X) ⟶ Hom(G⟦n⟧, Y)` is bijective for every `n` is an isomorphism. -/
theorem isIso_of_generator_hom_bijective (generator : C)
    (hgenerator : (ObjectProperty.singleton generator).IsWeakTriangulatedGenerator)
    {source target : C} (morphism : source ⟶ target)
    (hhom : ∀ object, (ObjectProperty.singleton generator).shiftClosure ℤ object →
      Function.Bijective (fun map : object ⟶ source ↦ map ≫ morphism)) : IsIso morphism := by
  let property := (ObjectProperty.singleton generator).shiftClosure ℤ
  obtain ⟨cone, next, boundary, htriangle⟩ := distinguished_cocone_triangle morphism
  refine (Triangle.isZero₃_iff_isIso₁ _ htriangle).1 (hgenerator _ fun {object} map hobject ↦ ?_)
  have hzero : boundary ≫ morphism⟦(1 : ℤ)⟧' = 0 := comp_distTriang_mor_zero₃₁ _ htriangle
  have hboundary : map ≫ boundary = 0 := by
    refine eq_zero_of_comp_shift_map_eq_zero (b := morphism) (fun other hother ↦ ?_) _ ?_
    · exact (hhom _ (property.le_shift (-1 : ℤ) _ hobject)).1 (by simpa using hother)
    · simp only [Category.assoc, hzero, comp_zero]
  obtain ⟨lift, hlift⟩ := Triangle.coyoneda_exact₃ _ htriangle map hboundary
  obtain ⟨preimage, hpreimage⟩ := (hhom _ hobject).2 lift
  rw [hlift, ← hpreimage, Category.assoc]
  change preimage ≫ (morphism ≫ next) = 0
  have hnext : morphism ≫ next = 0 := comp_distTriang_mor_zero₁₂ _ htriangle
  rw [hnext, comp_zero]

end CategoryTheory.Pretriangulated

end
