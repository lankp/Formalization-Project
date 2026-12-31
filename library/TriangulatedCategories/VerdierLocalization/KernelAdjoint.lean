/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Ring
public import Preliminaries.DerivedCategories.AdmissibleSubcategories

/-!
# Adjoints of the inclusion of a kernel

Let `L : C ⥤ D` be an exact functor of pretriangulated categories with a fully faithful right
adjoint `R`, and let `i : K ⥤ C` be fully faithful with essential image the kernel of `L`.  Then
`i` has a right adjoint `s`, and if `R` has a right adjoint, so does `s`.

## Main results

* `CategoryTheory.Adjunction.isLeftAdjoint_of_essImage_eq_kernel`: `i` has a right adjoint.
* `CategoryTheory.Adjunction.isLeftAdjoint_of_essImage_eq_kernel_of_adjunction`: if `R` has a right
  adjoint, a right adjoint of `i` has a right adjoint.

## References

* N. Gao, C. Psaroudakis, *Ladders of compactly generated triangulated categories and preprojective
  algebras*, Lemma 2.2
* Stacks Project, Tags [0CQQ](https://stacks.math.columbia.edu/tag/0CQQ) and
  [0CQS](https://stacks.math.columbia.edu/tag/0CQS)
-/

public section

open CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace CategoryTheory

/-- A fully faithful functor `F` has a right adjoint if and only if the inclusion of its essential
image has one. -/
theorem Functor.isLeftAdjoint_iff_isLeftAdjoint_ι_essImage {A : Type u₁} [Category.{v₁} A]
    {B : Type u₂} [Category.{v₂} B] (F : A ⥤ B) [F.Full] [F.Faithful] :
    F.IsLeftAdjoint ↔ F.essImage.ι.IsLeftAdjoint := by
  rw [← F.toEssImage.isLeftAdjoint_comp_iff_right F.essImage.ι]
  exact ⟨fun _ ↦ Functor.isLeftAdjoint_of_iso F.toEssImageCompι.symm,
    fun _ ↦ Functor.isLeftAdjoint_of_iso F.toEssImageCompι⟩

namespace Adjunction

variable {C : Type u₁} {D : Type u₂} {K : Type u₃} [Category.{v₁} C] [Category.{v₂} D]
  [Category.{v₃} K] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasZeroObject D] [HasShift D ℤ]
  [Preadditive D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D]
  {L : C ⥤ D} {R : D ⥤ C} [L.CommShift ℤ] [L.IsTriangulated] [R.Full] [R.Faithful]
  {i : K ⥤ C} [i.Full] [i.Faithful]

/-- For `L ⊣ R` with `L` exact and `R` fully faithful, every object `X` lies in a distinguished
triangle `N ⟶ X ⟶ R (L X) ⟶ N⟦1⟧` on the unit, and `N` is in the kernel of `L`. -/
theorem exists_distTriang_unit (adj : L ⊣ R) (X : C) :
    ∃ (N : C) (f : N ⟶ X) (h : R.obj (L.obj X) ⟶ N⟦(1 : ℤ)⟧),
      Triangle.mk f (adj.unit.app X) h ∈ distTriang C ∧ L.kernel N := by
  obtain ⟨N, f, h, hT⟩ := distinguished_cocone_triangle₁ (adj.unit.app X)
  have : IsIso (L.map (adj.unit.app X)) := inferInstance
  exact ⟨N, f, h, hT, (Triangle.isZero₁_iff_isIso₂ _ (L.map_distinguished _ hT)).2 this⟩

/-- The right orthogonal of the kernel of an exact functor `L` is the essential image of a fully
faithful right adjoint `R` of `L`. -/
theorem essImage_eq_rightOrthogonal_kernel (adj : L ⊣ R) :
    R.essImage = L.kernel.rightOrthogonal := by
  have := (L.isTriangulated_and_isSaturated_kernel).1
  have hR (P : D) : L.kernel.rightOrthogonal (R.obj P) := fun X _ hX ↦
    (adj.homEquiv X P).symm.injective (IsZero.eq_of_src hX _ _)
  refine le_antisymm (fun X ⟨P, ⟨a⟩⟩ ↦ ObjectProperty.prop_of_iso _ a (hR P)) fun X hX ↦ ?_
  obtain ⟨N, f, h, hT, hN⟩ := exists_distTriang_unit adj X
  have hN' : L.kernel.rightOrthogonal N :=
    ObjectProperty.ext_of_isTriangulatedClosed₁ _ _ hT hX (hR _)
  have : IsIso (adj.unit.app X) :=
    (Triangle.isZero₁_iff_isIso₂ _ hT).1 ((IsZero.iff_id_eq_zero N).2 (hN' (𝟙 N) hN))
  exact ⟨_, ⟨(asIso (adj.unit.app X)).symm⟩⟩

/-- **The inclusion of a kernel has a right adjoint.**  Let `L : C ⥤ D` be an exact functor with a
fully faithful right adjoint, and `i : K ⥤ C` fully faithful with essential image the kernel of
`L`.  Then `i` has a right adjoint.  The proof uses the characterization of right admissible
subcategories, [Stacks, Tag 0CQS]. -/
theorem isLeftAdjoint_of_essImage_eq_kernel (adj : L ⊣ R) (hi : i.essImage = L.kernel) :
    i.IsLeftAdjoint := by
  have := (L.isTriangulated_and_isSaturated_kernel).1
  rw [i.isLeftAdjoint_iff_isLeftAdjoint_ι_essImage, hi,
    (ObjectProperty.isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated
      L.kernel).1, eq_top_iff, ← essImage_eq_rightOrthogonal_kernel adj]
  intro X _
  obtain ⟨N, f, h, hT, hN⟩ := exists_distTriang_unit adj X
  exact ⟨N, _, f, _, h, hT, hN, R.obj_mem_essImage _⟩

omit [R.Full] [R.Faithful] in
/-- If `i ⊣ s` and the essential image of the fully faithful `i` is the kernel of an exact
functor `L`, the cone of the counit `i (s X) ⟶ X` is right orthogonal to the kernel of `L`
([Stacks, Tag 0CQQ]). -/
theorem trW_rightOrthogonal_kernel_counit (hi : i.essImage = L.kernel) {s : C ⥤ K}
    (adj' : i ⊣ s) (X : C) : L.kernel.rightOrthogonal.trW (adj'.counit.app X) := by
  have := (L.isTriangulated_and_isSaturated_kernel).1
  obtain ⟨Z, g, h, hT⟩ := distinguished_cocone_triangle (adj'.counit.app X)
  refine ObjectProperty.trW.mk _ hT fun W a hW ↦
    (DCAG.Triangulated.RightOrthogonal.inRightOrthogonal_iff_postcomp_bijective L.kernel
      (fun n A hA ↦ ⟨_, L.kernel.le_shift n _ hA, ⟨Iso.refl _⟩⟩) _ hT).2 (fun W hW ↦ ?_) W hW a
  rw [← hi] at hW
  obtain ⟨M, ⟨b⟩⟩ := hW
  let hff := Functor.FullyFaithful.ofFullyFaithful i
  have h : (fun a : W ⟶ i.obj (s.obj X) ↦ a ≫ adj'.counit.app X) = b.homFromEquiv ∘
      (adj'.homEquiv M X).symm ∘ hff.homEquiv.symm ∘ b.homFromEquiv.symm := by
    ext a
    simp [Adjunction.homEquiv_counit, hff, Functor.FullyFaithful.homEquiv]
  exact h ▸ b.homFromEquiv.bijective.comp ((adj'.homEquiv M X).symm.bijective.comp
    (hff.homEquiv.symm.bijective.comp b.homFromEquiv.symm.bijective))

omit [R.Full] [R.Faithful] [i.Full] [i.Faithful] in
/-- A right adjoint `s` of a functor `i` whose essential image lies in the kernel of an exact
functor `L` inverts the morphisms whose cone is right orthogonal to that kernel. -/
theorem isIso_map_of_trW_rightOrthogonal_kernel (hi : i.essImage ≤ L.kernel) {s : C ⥤ K}
    (adj' : i ⊣ s) {X Y : C} (p : X ⟶ Y) (hp : L.kernel.rightOrthogonal.trW p) :
    IsIso (s.map p) := by
  have := (L.isTriangulated_and_isSaturated_kernel).1
  refine (isIso_iff_yoneda_map_bijective _).2 fun W ↦ ?_
  have hW : L.kernel.rightOrthogonal.trW.isColocal (i.obj W) := by
    rw [ObjectProperty.isColocal_trW]
    exact ObjectProperty.le_leftOrthogonal_rightOrthogonal _ _ (hi _ (i.obj_mem_essImage W))
  have h : (fun g : W ⟶ s.obj X ↦ g ≫ s.map p) =
      adj'.homEquiv W Y ∘ (fun g : i.obj W ⟶ X ↦ g ≫ p) ∘ (adj'.homEquiv W X).symm := by
    ext g
    simp [Adjunction.homEquiv_naturality_right]
  exact h ▸ (adj'.homEquiv W Y).bijective.comp ((hW _ hp).comp (adj'.homEquiv W X).symm.bijective)

/-- **The right adjoint of the inclusion of a kernel has a right adjoint.**  Let `L : C ⥤ D` be an
exact functor with a fully faithful right adjoint `R` that has itself a right adjoint, and
`i : K ⥤ C` fully faithful with essential image the kernel of `L`.  Then every right adjoint `s` of
`i` has a right adjoint.  The proof uses the characterization of right admissible subcategories,
[Stacks, Tag 0CQS], for the essential image of `R`. -/
theorem isLeftAdjoint_of_essImage_eq_kernel_of_adjunction (adj : L ⊣ R)
    (hi : i.essImage = L.kernel) [R.IsLeftAdjoint] {s : C ⥤ K} (adj' : i ⊣ s) :
    s.IsLeftAdjoint := by
  have := (L.isTriangulated_and_isSaturated_kernel).1
  have hR := essImage_eq_rightOrthogonal_kernel adj
  set B := L.kernel.rightOrthogonal
  have htop : B.extensionProduct B.rightOrthogonal = ⊤ := by
    rw [←
      (ObjectProperty.isLeftAdjoint_ι_iff_extensionProduct_rightOrthogonal_eq_top_and_isSaturated
        B).1, ← hR, ← R.isLeftAdjoint_iff_isLeftAdjoint_ι_essImage]
    infer_instance
  have hdec (M : K) : B.extensionProduct B.rightOrthogonal (i.obj M) := by rw [htop]; trivial
  choose b G f p h hT hb hG using hdec
  have hp (M : K) : IsIso (s.map (p M)) :=
    isIso_map_of_trW_rightOrthogonal_kernel hi.le adj' _ (ObjectProperty.trW.mk' _ (hT M) (hb M))
  -- the universal morphism `s (G M) ⟶ M`
  let u (M : K) : s.obj (G M) ≅ M :=
    (asIso (s.map (p M))).symm ≪≫ (asIso (adj'.unit.app M)).symm
  have hu (X : C) (M : K) : Function.Bijective fun k : X ⟶ G M ↦ s.map k ≫ (u M).hom := by
    have hM : B.trW.isLocal (G M) := by
      rw [ObjectProperty.isLocal_trW]
      exact hG M
    have h : (fun k : X ⟶ G M ↦ s.map k ≫ (u M).hom) = (u M).homToEquiv ∘ adj'.homEquiv _ _ ∘
        fun k : X ⟶ G M ↦ adj'.counit.app X ≫ k := by
      ext k
      simp [Adjunction.homEquiv_unit]
    exact h ▸ (u M).homToEquiv.bijective.comp ((adj'.homEquiv _ _).bijective.comp
      (hM _ (trW_rightOrthogonal_kernel_counit hi adj' X)))
  let e (X : C) (M : K) : (s.obj X ⟶ M) ≃ (X ⟶ G M) := (Equiv.ofBijective _ (hu X M)).symm
  have he (X : C) (M : K) (k : s.obj X ⟶ M) : s.map (e X M k) ≫ (u M).hom = k :=
    (Equiv.ofBijective _ (hu X M)).apply_symm_apply k
  refine ⟨_, ⟨Adjunction.adjunctionOfEquivRight e fun X' X M φ k ↦ (hu X' M).injective ?_⟩⟩
  simp only [he, Functor.map_comp, Category.assoc]

end Adjunction

end CategoryTheory
