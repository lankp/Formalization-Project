/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/DistinguishedOfIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated

/-!
# Distinguished triangles and isomorphisms of their objects

## Main results

* `CategoryTheory.Pretriangulated.exists_distinguished_of_iso`: two composable morphisms that are
  isomorphic to the first two morphisms of a distinguished triangle are themselves the first two of
  a distinguished triangle.
* `CategoryTheory.Pretriangulated.distTriang_of_iso_obj₂`: in a distinguished triangle the second
  object may be replaced by an isomorphic one.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace CategoryTheory.Pretriangulated

/-- Two composable morphisms that are isomorphic to the first two morphisms of a distinguished
triangle are themselves the first two of a distinguished triangle. -/
lemma exists_distinguished_of_iso
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
    (T : Triangle C) (hT : T ∈ distTriang C)
    (e₁ : X ≅ T.obj₁) (e₂ : Y ≅ T.obj₂) (e₃ : Z ≅ T.obj₃)
    (h₁ : f ≫ e₂.hom = e₁.hom ≫ T.mor₁)
    (h₂ : g ≫ e₃.hom = e₂.hom ≫ T.mor₂) :
    ∃ δ : Z ⟶ X⟦(1 : ℤ)⟧, Triangle.mk f g δ ∈ distTriang C := by
  refine ⟨e₃.hom ≫ T.mor₃ ≫ e₁.inv⟦(1 : ℤ)⟧',
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ e₁ e₂ e₃ h₁ h₂ ?_)⟩
  dsimp
  simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, e₁.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.comp_id]

/-- In a distinguished triangle `T` the second object may be replaced by an object `A` isomorphic to
it. -/
lemma distTriang_of_iso_obj₂
    {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ n : ℤ, (CategoryTheory.shiftFunctor C n).Additive] [Pretriangulated C]
    {T : Triangle C} (hT : T ∈ distTriang C) {A : C} (e : T.obj₂ ≅ A)
    (a : T.obj₁ ⟶ A) (b : A ⟶ T.obj₃)
    (c : T.obj₃ ⟶ (CategoryTheory.shiftFunctor C (1 : ℤ)).obj T.obj₁)
    (ha : a ≫ e.inv = T.mor₁) (hb : b = e.inv ≫ T.mor₂) (hc : c = T.mor₃) :
    Triangle.mk a b c ∈ distTriang C :=
  isomorphic_distinguished T hT _
    (Triangle.isoMk _ _ (Iso.refl _) e.symm (Iso.refl _)
      (ha.trans (Category.id_comp _).symm) ((Category.comp_id _).trans hb)
      (by simpa using hc))

end CategoryTheory.Pretriangulated
