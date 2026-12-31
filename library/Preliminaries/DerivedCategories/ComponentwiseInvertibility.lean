/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ComponentwiseInvertibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Mathlib.CategoryTheory.MorphismProperty.Basic
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Biproducts
public import Preliminaries.Tags.StacksAttribute

/-!
# The objects at which a natural transformation is an isomorphism

Let `α : F ⟶ G` be a natural transformation. This file shows that the objects `X` for which
`α.app X` is an isomorphism are closed under retracts, finite biproducts and, for exact functors,
distinguished triangles.

## Main results

* `DCAG.CategoryTheory.ComponentwiseInvertibility.isIso_app_of_splitRetract`,
  `DCAG.CategoryTheory.ComponentwiseInvertibility.isIso_app_of_biproduct`: closure under retracts
  and finite biproducts.
* `DCAG.CategoryTheory.ComponentwiseInvertibility.isIso_of_five`: the five lemma for five morphisms
  between two distinguished triangles.
* `DCAG.CategoryTheory.ComponentwiseInvertibility.isIso_app_third_of_distinguished`,
  `DCAG.CategoryTheory.ComponentwiseInvertibility.isIso_app_middle_of_all_shifts`: closure under
  distinguished triangles.

## Implementation notes

The natural transformation `α` is not assumed to be compatible with the shifts. It therefore does
not give morphisms of triangles, and the five lemma is stated for five independent morphisms.

## References

* [Stacks Project, Tag 014A](https://stacks.math.columbia.edu/tag/014A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open CategoryTheory.Preadditive

namespace DCAG.CategoryTheory.ComponentwiseInvertibility

/-- If a natural transformation is an isomorphism at `B`, then it is one at every retract of `B`. -/
theorem isIso_app_of_splitRetract {C D : Type*} [Category* C] [Category* D]
    (F G : C ⥤ D) (α : F ⟶ G) {A B : C} (i : A ⟶ B) (r : B ⟶ A) (hir : i ≫ r = 𝟙 A)
    (hB : IsIso (α.app B)) : IsIso (α.app A) := by
  refine ⟨G.map i ≫ inv (α.app B) ≫ F.map r, ?_, ?_⟩
  · rw [← α.naturality_assoc, IsIso.hom_inv_id_assoc, ← F.map_comp, hir, F.map_id]
  · simp only [Category.assoc, α.naturality, IsIso.inv_hom_id_assoc]
    rw [← G.map_comp, hir, G.map_id]

/-- If a natural transformation of additive functors is an isomorphism at the objects `X i` of a
finite family, then it is one at their biproduct. -/
theorem isIso_app_of_biproduct {C D : Type*} [Category* C] [Category* D]
    [Preadditive C] [Preadditive D] [HasFiniteBiproducts C] [HasFiniteBiproducts D]
    (F G : C ⥤ D) [F.Additive] [G.Additive] {ι : Type*} [Finite ι] (X : ι → C)
    [PreservesBiproduct X F] [PreservesBiproduct X G] (α : F ⟶ G)
    (h : ∀ i, IsIso (α.app (X i))) : IsIso (α.app (⨁ X)) := by
  classical
  let e : (⨁ fun i ↦ F.obj (X i)) ≅ ⨁ fun i ↦ G.obj (X i) :=
    biproduct.mapIso fun i ↦ asIso (α.app (X i))
  have hnat : (F.mapBiproduct X).hom ≫ e.hom =
      α.app (⨁ X) ≫ (G.mapBiproduct X).hom := by
    simp only [Functor.mapBiproduct_hom]
    apply biproduct.hom_ext
    intro i
    dsimp only [e, biproduct.mapIso]
    calc
      _ = F.map (biproduct.π X i) ≫ α.app (X i) := by
        rw [Category.assoc, biproduct.map_π, ← Category.assoc, biproduct.lift_π]
        simp
      _ = α.app (⨁ X) ≫ G.map (biproduct.π X i) := α.naturality _
      _ = _ := by simp only [Category.assoc, biproduct.lift_π]
  have : IsIso ((α.app (⨁ X)) ≫ (G.mapBiproduct X).hom) := by
    rw [← hnat]
    infer_instance
  exact IsIso.of_isIso_comp_right _ (G.mapBiproduct X).hom

/-- Let two distinguished triangles be connected by four morphisms that commute with the morphisms
of the triangles. If the first, second and fourth morphisms are isomorphisms, then the third is a
monomorphism. -/
private theorem mono_of_five {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (T T' : Triangle C) (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (a₁ : T.obj₁ ⟶ T'.obj₁) (a₂ : T.obj₂ ⟶ T'.obj₂) (a₃ : T.obj₃ ⟶ T'.obj₃)
    (a₄ : T.obj₁⟦(1 : ℤ)⟧ ⟶ T'.obj₁⟦(1 : ℤ)⟧) [IsIso a₁] [IsIso a₂] [IsIso a₄]
    (h₁ : T.mor₁ ≫ a₂ = a₁ ≫ T'.mor₁) (h₂ : T.mor₂ ≫ a₃ = a₂ ≫ T'.mor₂)
    (h₃ : T.mor₃ ≫ a₄ = a₃ ≫ T'.mor₃) : Mono a₃ := by
  rw [mono_iff_cancel_zero]
  intro A x hx
  obtain ⟨t, rfl⟩ := T.coyoneda_exact₃ hT x (by
    rw [← cancel_mono a₄, Category.assoc, h₃, ← Category.assoc, hx]
    simp)
  obtain ⟨s, hs⟩ := T'.coyoneda_exact₂ hT' (t ≫ a₂) (by
    rw [Category.assoc, ← h₂, ← Category.assoc]
    exact hx)
  have ht : t = (s ≫ inv a₁) ≫ T.mor₁ := by
    rw [← cancel_mono a₂, Category.assoc, h₁]
    simpa only [Category.assoc, IsIso.inv_hom_id_assoc] using hs
  rw [ht, Category.assoc, comp_distTriang_mor_zero₁₂ T hT, comp_zero]

/-- The five lemma: let two distinguished triangles be connected by five morphisms that commute with
the four morphisms of the triangles. If the first, second, fourth and fifth morphisms are
isomorphisms, then so is the third. -/
@[stacks 014A "for five independent morphisms"]
theorem isIso_of_five {C : Type*} [Category* C] [HasShift C ℤ] [Preadditive C]
    [HasZeroObject C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    (T T' : Triangle C) (hT : T ∈ distTriang C) (hT' : T' ∈ distTriang C)
    (a₁ : T.obj₁ ⟶ T'.obj₁) (a₂ : T.obj₂ ⟶ T'.obj₂) (a₃ : T.obj₃ ⟶ T'.obj₃)
    (a₄ : T.obj₁⟦(1 : ℤ)⟧ ⟶ T'.obj₁⟦(1 : ℤ)⟧)
    (a₅ : T.obj₂⟦(1 : ℤ)⟧ ⟶ T'.obj₂⟦(1 : ℤ)⟧)
    (ha₁ : IsIso a₁) (ha₂ : IsIso a₂) (ha₄ : IsIso a₄) (ha₅ : IsIso a₅)
    (h₁ : T.mor₁ ≫ a₂ = a₁ ≫ T'.mor₁)
    (h₂ : T.mor₂ ≫ a₃ = a₂ ≫ T'.mor₂)
    (h₃ : T.mor₃ ≫ a₄ = a₃ ≫ T'.mor₃)
    (h₄ : T.mor₁⟦(1 : ℤ)⟧' ≫ a₅ = a₄ ≫ T'.mor₁⟦(1 : ℤ)⟧') :
    IsIso a₃ := by
  have := ha₁
  have := ha₂
  have := ha₄
  have := ha₅
  have := mono_of_five T T' hT hT' a₁ a₂ a₃ a₄ h₁ h₂ h₃
  apply isIso_of_yoneda_map_bijective
  intro A
  refine ⟨fun x y h ↦ (cancel_mono a₃).1 h, ?_⟩
  intro y
  let z := y ≫ T'.mor₃ ≫ inv a₄
  obtain ⟨x, hx⟩ := T.coyoneda_exact₁ hT z (by
    rw [← cancel_mono a₅, Category.assoc, h₄]
    dsimp [z]
    simp only [Category.assoc, IsIso.inv_hom_id_assoc, zero_comp]
    rw [comp_distTriang_mor_zero₃₁ T' hT', comp_zero])
  have hx' : x ≫ a₃ ≫ T'.mor₃ = y ≫ T'.mor₃ := by
    rw [← h₃, ← Category.assoc, ← hx]
    dsimp [z]
    simp
  obtain ⟨t, ht⟩ := T'.coyoneda_exact₃ hT' (y - x ≫ a₃) (by
    rw [sub_comp, Category.assoc, hx', sub_self])
  refine ⟨x + (t ≫ inv a₂) ≫ T.mor₂, ?_⟩
  change (x + (t ≫ inv a₂) ≫ T.mor₂) ≫ a₃ = y
  rw [add_comp, Category.assoc, h₂]
  simp only [Category.assoc, IsIso.inv_hom_id_assoc]
  rw [← ht, add_sub_cancel]

/-- Let `α` be a natural transformation of exact functors. If `α` is an isomorphism at the first two
objects of a distinguished triangle and at their shifts by one, then it is one at the third
object. -/
theorem isIso_app_third_of_distinguished {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (F G : C ⥤ D) [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (α : F ⟶ G) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : IsIso (α.app T.obj₁)) (h₂ : IsIso (α.app T.obj₂))
    (h₁' : IsIso (α.app (T.obj₁⟦(1 : ℤ)⟧))) (h₂' : IsIso (α.app (T.obj₂⟦(1 : ℤ)⟧))) :
    IsIso (α.app T.obj₃) := by
  have := h₁
  have := h₂
  have := h₁'
  have := h₂'
  let a (X : C) := (F.commShiftIso (1 : ℤ)).inv.app X ≫
    α.app (X⟦(1 : ℤ)⟧) ≫ (G.commShiftIso (1 : ℤ)).hom.app X
  have ha (X : C) (hX : IsIso (α.app (X⟦(1 : ℤ)⟧))) : IsIso (a X) := by
    dsimp only [a]
    infer_instance
  apply isIso_of_five (F.mapTriangle.obj T) (G.mapTriangle.obj T)
    (F.map_distinguished T hT) (G.map_distinguished T hT)
    (α.app T.obj₁) (α.app T.obj₂) (α.app T.obj₃) (a T.obj₁) (a T.obj₂) h₁ h₂
    (ha _ h₁') (ha _ h₂')
  · exact α.naturality T.mor₁
  · exact α.naturality T.mor₂
  · dsimp [a, Functor.mapTriangle]
    simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
    rw [← Category.assoc, α.naturality T.mor₃, Category.assoc]
  · dsimp [a, Functor.mapTriangle]
    have hf := (F.commShiftIso (1 : ℤ)).inv.naturality T.mor₁
    have hg := (G.commShiftIso (1 : ℤ)).hom.naturality T.mor₁
    dsimp only [Functor.comp_map] at hf hg
    simp only [Category.assoc]
    rw [← Category.assoc, hf]
    simp only [Category.assoc]
    rw [← Category.assoc (F.map (T.mor₁⟦(1 : ℤ)⟧')), α.naturality]
    simp only [Category.assoc]
    rw [hg]

/-- Let `α` be a natural transformation of exact functors. If `α` is an isomorphism at all shifts of
the first and third objects of a distinguished triangle, then it is one at all shifts of the second
object. -/
theorem isIso_app_middle_of_all_shifts {C D : Type*} [Category* C] [Category* D]
    [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
    [HasZeroObject C] [HasZeroObject D]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
    [Pretriangulated C] [Pretriangulated D]
    (F G : C ⥤ D) [F.CommShift ℤ] [G.CommShift ℤ] [F.IsTriangulated] [G.IsTriangulated]
    (α : F ⟶ G) (T : Triangle C) (hT : T ∈ distTriang C)
    (h₁ : ∀ n : ℤ, IsIso (α.app (T.obj₁⟦n⟧)))
    (h₃ : ∀ n : ℤ, IsIso (α.app (T.obj₃⟦n⟧))) :
    ∀ n : ℤ, IsIso (α.app (T.obj₂⟦n⟧)) := by
  intro n
  let S := (shiftFunctor (Triangle C) n).obj T
  have hS : S ∈ distTriang C := T.shift_distinguished hT n
  have h' (X : C) (hX : ∀ m : ℤ, IsIso (α.app (X⟦m⟧))) (m : ℤ) :
      IsIso (α.app ((X⟦n⟧)⟦m⟧)) :=
    (α.isIso_app_iff_of_iso ((shiftFunctorAdd C n m).app X)).1 (hX (n + m))
  exact isIso_app_third_of_distinguished F G α S.invRotate (inv_rot_of_distTriang S hS)
    (h' _ h₃ (-1)) (h₁ n)
    ((α.isIso_app_iff_of_iso
      ((shiftFunctorCompIsoId C (-1 : ℤ) 1 (by simp)).app S.obj₃)).2 (h₃ n))
    (h' _ h₁ 1)

end DCAG.CategoryTheory.ComponentwiseInvertibility

end
