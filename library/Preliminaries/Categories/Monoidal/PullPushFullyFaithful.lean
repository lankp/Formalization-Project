/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Monoidal.ProjectionFormulaComparisonMap
import Preliminaries.Categories.Adjunction.InternalHomTraceBaseChange

/-!
# Full faithfulness of a pull-push functor and the projection formula

Let `L₁ ⊣ R₁` and `L₂ ⊣ R₂` be adjunctions into one braided monoidal category, with `L₁` and `L₂`
monoidal and fully faithful and with the projection formula.  If the twists by the invertible
objects `N` and `M` are related by morphisms that `R₁` and `R₂` invert, then `L₁ ⋙ R₂` is bijective
on the morphisms out of `P₁ ⊗ N`, for every `P₁` whose value under `L₁` is a value of `L₂`.

## Main results

* `CategoryTheory.Adjunction.isIso_unit_app_of_tensorUnit`: by the projection formula, the unit is
  an isomorphism as soon as it is one at `𝟙`.
* `CategoryTheory.Adjunction.isIso_map_transpose`: `R₁` inverts the transpose of a morphism that
  `R₂` inverts.
* `CategoryTheory.Adjunction.bijective_comp_map_of_iso`,
  `CategoryTheory.Adjunction.bijective_comp_map_tensor`: bijectivity on morphisms.
* `CategoryTheory.Adjunction.nonempty_iso_obj_tensor`: the values of `L₁ ⋙ R₂`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.Adjunction

section Factor

variable {A B W : Type*} [Category A] [Category B] [Category W]
  {L₁ : A ⥤ W} {L₂ : B ⥤ W} {R₂ : W ⥤ B}

/-- Let `L₁` and `L₂` be fully faithful, `L₂ ⊣ R₂`, and let `f : L₂ A' ⟶ L₁ G` be a morphism that
`R₂` inverts. If composition with `f` is bijective on the morphisms `L₁ G ⟶ L₁ B'`, then the functor
`L₁ ⋙ R₂` is bijective on the morphisms `G ⟶ B'`. -/
theorem bijective_comp_map [L₁.Full] [L₁.Faithful] [L₂.Full] [L₂.Faithful] (adj : L₂ ⊣ R₂)
    {G B' : A} {A' : B} (f : L₂.obj A' ⟶ L₁.obj G) [IsIso (R₂.map f)]
    (h : Function.Bijective fun g : L₁.obj G ⟶ L₁.obj B' ↦ f ≫ g) :
    Function.Bijective ((L₁ ⋙ R₂).map : (G ⟶ B') → _) := by
  let e : A' ⟶ R₂.obj (L₁.obj G) := adj.homEquiv _ _ f
  have he : IsIso e := by
    simp only [e, Adjunction.homEquiv_unit]
    infer_instance
  have h₁ : Function.Bijective (L₁.map : (G ⟶ B') → _) := ⟨L₁.map_injective, L₁.map_surjective⟩
  refine (Function.Bijective.of_comp_iff' (asIso e).homFromEquiv.symm.bijective _).1 ?_
  have h₂ : ⇑(asIso e).homFromEquiv.symm ∘ (L₁ ⋙ R₂).map =
      adj.homEquiv A' (L₁.obj B') ∘ (fun g ↦ f ≫ g) ∘ L₁.map := by
    funext g
    simp [e, Adjunction.homEquiv_unit, Iso.homFromEquiv]
  rw [h₂]
  exact (adj.homEquiv A' (L₁.obj B')).bijective.comp (h.comp h₁)

/-- Let `L₁` and `L₂` be fully faithful and `L₂ ⊣ R₂`. If `L₁ G` is isomorphic to a value of `L₂`,
then the functor `L₁ ⋙ R₂` is bijective on the morphisms out of `G`. -/
theorem bijective_comp_map_of_iso [L₁.Full] [L₁.Faithful] [L₂.Full] [L₂.Faithful] (adj : L₂ ⊣ R₂)
    {G : A} {A' : B} (e : L₂.obj A' ≅ L₁.obj G) (B' : A) :
    Function.Bijective ((L₁ ⋙ R₂).map : (G ⟶ B') → _) :=
  adj.bijective_comp_map e.hom e.homFromEquiv.symm.bijective

/-- Let `L₂` be fully faithful and `L₂ ⊣ R₂`. If `L₁ G` is isomorphic to `L₂ A'`, then the value of
`L₁ ⋙ R₂` at `G` is isomorphic to `A'`. -/
theorem nonempty_iso_obj_of_iso [L₂.Full] [L₂.Faithful] (adj : L₂ ⊣ R₂) {G : A} {A' : B}
    (e : L₂.obj A' ≅ L₁.obj G) : Nonempty (A' ≅ (L₁ ⋙ R₂).obj G) :=
  ⟨asIso (adj.unit.app A') ≪≫ R₂.mapIso e⟩

end Factor

section Monoidal

variable {C W : Type*} [Category C] [Category W] [MonoidalCategory C] [MonoidalCategory W]
  {L : C ⥤ W} {R : W ⥤ C} [L.Monoidal] (adj : L ⊣ R)
  [∀ (K : C) (M : W), IsIso (adj.projectionMap K M)]

include adj in
/-- If the projection formula holds for `L ⊣ R`, then the morphisms inverted by `R` are stable under
the tensor product with a value of `L`. -/
private theorem isIso_map_whiskerLeft (K : C) {X Y : W} (f : X ⟶ Y) [IsIso (R.map f)] :
    IsIso (R.map (L.obj K ◁ f)) := by
  have h := adj.whiskerLeft_projectionMap K f
  rw [← IsIso.inv_comp_eq] at h
  rw [← h]
  infer_instance

include adj in
/-- The morphisms inverted by `R` are stable under the tensor product with a value of `L` on the
right. -/
private theorem isIso_map_whiskerRight [BraidedCategory W] (K : C) {X Y : W} (f : X ⟶ Y)
    [IsIso (R.map f)] : IsIso (R.map (f ▷ L.obj K)) := by
  have h : f ▷ L.obj K = (β_ _ _).hom ≫ L.obj K ◁ f ≫ (β_ _ _).inv := by simp
  have := adj.isIso_map_whiskerLeft K f
  rw [h, R.map_comp, R.map_comp]
  infer_instance

include adj in
omit [∀ (K : C) (M : W), IsIso (adj.projectionMap K M)] in
/-- Composition with a morphism that `R` inverts is bijective on the morphisms out of `𝟙`. -/
private theorem bijective_comp_tensorUnit {X Y : W} (f : X ⟶ Y) [IsIso (R.map f)] :
    Function.Bijective fun g : 𝟙_ W ⟶ X ↦ g ≫ f := by
  refine (Function.Bijective.of_comp_iff _
    (Functor.Monoidal.εIso L).homFromEquiv.symm.bijective).1 ?_
  convert (Functor.Monoidal.εIso L).homFromEquiv.symm.bijective.comp
    (InternalHomTrace.bijective_comp_of_isIso_map adj f inferInstance (𝟙_ C)) using 1
  funext g
  simp [Iso.homFromEquiv]

end Monoidal

/-- Two morphisms out of the same object, composition with each of which is bijective on its
endomorphisms, differ by an automorphism. -/
private theorem _root_.CategoryTheory.exists_iso_comp_eq {W : Type*} [Category W] {U H : W}
    (f g : U ⟶ H) (hf : Function.Bijective fun r : U ⟶ U ↦ r ≫ f)
    (hg : Function.Bijective fun r : U ⟶ U ↦ r ≫ g) : ∃ r : U ≅ U, r.hom ≫ g = f := by
  obtain ⟨r, hr⟩ := hg.2 f
  obtain ⟨r', hr'⟩ := hf.2 g
  dsimp only at hr hr'
  exact ⟨⟨r, r', hf.1 (by simp [hr', hr]), hg.1 (by simp [hr', hr])⟩, hr⟩

section Transpose

/-- The transpose `L₁ N' ⟶ L₂ M'` of `s : L₂ M ⟶ L₁ N`. -/
noncomputable def transpose {W : Type*} [Category W] [MonoidalCategory W] {n n' m m' : W}
    [ExactPairing n' n] [ExactPairing m' m] (s : m ⟶ n) : n' ⟶ m' :=
  (λ_ n').inv ≫ (η_ m' m ≫ m' ◁ s) ▷ n' ≫ (α_ _ _ _).hom ≫ m' ◁ ε_ n' n ≫ (ρ_ m').hom

/-- Under the adjunctions between the tensor products with dual objects, composition with `s ▷ Q`
becomes composition with the transpose of `s`. -/
private theorem tensorLeftHomEquiv_whiskerRight_comp {W : Type*} [Category W] [MonoidalCategory W]
    {n n' m m' Q Z : W} [ExactPairing n' n] [ExactPairing m' m] (s : m ⟶ n) (g : n ⊗ Q ⟶ Z) :
    tensorLeftHomEquiv Q m' m Z (s ▷ Q ≫ g) =
      tensorLeftHomEquiv Q n' n Z g ≫ transpose s ▷ Z := by
  obtain ⟨h, rfl⟩ := (tensorLeftHomEquiv Q n' n Z).symm.surjective g
  rw [Equiv.apply_symm_apply]
  simp only [tensorLeftHomEquiv, transpose, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk]
  calc
    _ = (λ_ Q).inv ≫ (η_ m' m ▷ Q ≫ (m' ⊗ m) ◁ h) ≫ (α_ _ _ _).hom ≫
          m' ◁ (s ▷ _ ≫ (α_ _ _ _).inv ≫ ε_ n' n ▷ Z ≫ (λ_ Z).hom) := by
      simp only [Category.assoc, associator_naturality_right_assoc,
        ← whiskerLeft_comp, whisker_exchange_assoc]
    _ = _ := by
      rw [← whisker_exchange, Category.assoc, ← leftUnitor_inv_naturality_assoc]
      monoidal

end Transpose

section Pair

open Functor.Monoidal Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C₁ C₂ W : Type*} [Category C₁] [Category C₂] [Category W] [MonoidalCategory C₁]
  [MonoidalCategory C₂] [MonoidalCategory W] [BraidedCategory W]
  {L₁ : C₁ ⥤ W} {R₁ : W ⥤ C₁} {L₂ : C₂ ⥤ W} {R₂ : W ⥤ C₂} [L₁.Monoidal] [L₂.Monoidal]
  (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂)
  [∀ (K : C₁) (M : W), IsIso (adj₁.projectionMap K M)]
  [∀ (K : C₂) (M : W), IsIso (adj₂.projectionMap K M)]
  {N N' : C₁} {M M' : C₂} [ExactPairing N' N] [ExactPairing M' M] [IsIso (ε_ N' N)]
  [IsIso (η_ M' M)]
  (s : L₂.obj M ⟶ L₁.obj N) [IsIso (R₂.map s)] (u : L₁.obj N' ⟶ L₂.obj M') [IsIso (R₁.map u)]

attribute [local instance] ExactPairing.map

include adj₁ adj₂ u in
/-- Let `s : L₂ M ⟶ L₁ N` be inverted by `R₂`, and suppose that some morphism `u : L₁ N' ⟶ L₂ M'` is
inverted by `R₁`.  Then `R₁` inverts the transpose of `s`. -/
theorem isIso_map_transpose : IsIso (R₁.map (transpose s : L₁.obj N' ⟶ L₂.obj M')) := by
  let t : 𝟙_ W ⟶ L₂.obj M' ⊗ L₁.obj N := η_ (L₂.obj M') (L₂.obj M) ≫ L₂.obj M' ◁ s
  let v : 𝟙_ W ⟶ L₂.obj M' ⊗ L₁.obj N :=
    ε L₁ ≫ L₁.map (inv (ε_ N' N)) ≫ δ L₁ N N' ≫ L₁.obj N ◁ u ≫ (β_ _ _).hom
  have h₁ := adj₁.isIso_map_whiskerLeft N u
  have h₂ := adj₂.isIso_map_whiskerLeft M' s
  have hη : IsIso (η_ (L₂.obj M') (L₂.obj M)) :=
    inferInstanceAs (IsIso (ε L₂ ≫ L₂.map (η_ M' M) ≫ δ L₂ M' M))
  have hε : IsIso (ε_ (L₁.obj N') (L₁.obj N)) :=
    inferInstanceAs (IsIso (μ L₁ N N' ≫ L₁.map (ε_ N' N) ≫ η L₁))
  have hv : IsIso (R₁.map v) := by
    simp only [v, Functor.map_comp]
    infer_instance
  have ht₂ : IsIso (R₂.map t) := by
    simp only [t, Functor.map_comp]
    infer_instance
  obtain ⟨r, hr⟩ := exists_iso_comp_eq t v
    (adj₂.bijective_comp_tensorUnit _) (adj₁.bijective_comp_tensorUnit _)
  have ht : IsIso (R₁.map t) := by
    rw [← hr, R₁.map_comp]
    infer_instance
  have ht' := adj₁.isIso_map_whiskerRight N' t
  simp only [transpose, Functor.map_comp]
  infer_instance

include adj₁ adj₂ s u in
/-- If `L₁ P₁` is isomorphic to a value of `L₂`, then `L₁ ⋙ R₂` is bijective on the morphisms out of
`N ⊗ P₁`. -/
theorem bijective_comp_map_tensor [L₁.Full] [L₁.Faithful] [L₂.Full] [L₂.Faithful]
    {P₁ : C₁} {P₂ : C₂} (θ : L₂.obj P₂ ≅ L₁.obj P₁) (B : C₁) :
    Function.Bijective ((L₁ ⋙ R₂).map : (N ⊗ P₁ ⟶ B) → _) := by
  have h₁ := isIso_map_transpose adj₁ adj₂ s u
  have h₂ := adj₁.isIso_map_whiskerRight B (transpose s : L₁.obj N' ⟶ L₂.obj M')
  have h₃ := adj₂.isIso_map_whiskerRight P₂ s
  have key : Function.Bijective fun g : L₁.obj N ⊗ L₁.obj P₁ ⟶ L₁.obj B ↦
      s ▷ L₁.obj P₁ ≫ g := by
    refine (Function.Bijective.of_comp_iff'
      (tensorLeftHomEquiv _ (L₂.obj M') (L₂.obj M) _).bijective _).1 ?_
    have h : ⇑(tensorLeftHomEquiv _ (L₂.obj M') (L₂.obj M) _) ∘
        (fun g : L₁.obj N ⊗ L₁.obj P₁ ⟶ L₁.obj B ↦ s ▷ L₁.obj P₁ ≫ g) =
        (fun g ↦ g ≫ transpose s ▷ L₁.obj B) ∘
          tensorLeftHomEquiv _ (L₁.obj N') (L₁.obj N) _ :=
      funext fun g ↦ tensorLeftHomEquiv_whiskerRight_comp s g
    rw [h]
    exact (InternalHomTrace.bijective_comp_of_isIso_map adj₁ _ inferInstance P₁).comp
      (Equiv.bijective _)
  let f : L₂.obj (M ⊗ P₂) ⟶ L₁.obj (N ⊗ P₁) :=
    δ L₂ M P₂ ≫ s ▷ L₂.obj P₂ ≫ L₁.obj N ◁ θ.hom ≫ μ L₁ N P₁
  have hf : IsIso (R₂.map f) := by
    simp only [f, Functor.map_comp]
    infer_instance
  refine adj₂.bijective_comp_map f ?_
  have e : (fun g : L₁.obj (N ⊗ P₁) ⟶ L₁.obj B ↦ f ≫ g) =
      ((μIso L₂ M P₂).symm ≪≫ whiskerLeftIso _ θ).homFromEquiv.symm ∘
        (fun g ↦ s ▷ L₁.obj P₁ ≫ g) ∘ (μIso L₁ N P₁).homFromEquiv.symm := by
    funext g
    simp [f, Iso.homFromEquiv, whisker_exchange_assoc]
  rw [e]
  exact (Equiv.bijective _).comp (key.comp (Equiv.bijective _))

include adj₁ adj₂ s u in
/-- `bijective_comp_map_tensor` with the factors in the other order. -/
theorem bijective_comp_map_tensor_right [BraidedCategory C₁] [L₁.Full] [L₁.Faithful] [L₂.Full]
    [L₂.Faithful] {P₁ : C₁} {P₂ : C₂} (θ : L₂.obj P₂ ≅ L₁.obj P₁) (B : C₁) :
    Function.Bijective ((L₁ ⋙ R₂).map : (P₁ ⊗ N ⟶ B) → _) := by
  have h := bijective_comp_map_tensor adj₁ adj₂ s u θ B
  have e : ((L₁ ⋙ R₂).map : (P₁ ⊗ N ⟶ B) → _) =
      ((L₁ ⋙ R₂).mapIso (β_ P₁ N)).homFromEquiv.symm ∘ (L₁ ⋙ R₂).map ∘
        (β_ P₁ N).homFromEquiv := by
    funext g
    simp [Iso.homFromEquiv]
  rw [e]
  exact (Equiv.bijective _).comp (h.comp (Equiv.bijective _))

omit [BraidedCategory W] [∀ (K : C₁) (M : W), IsIso (adj₁.projectionMap K M)] in
include adj₂ s in
/-- The value of `L₁ ⋙ R₂` at `P₁ ⊗ N` is `P₂ ⊗ M`. -/
theorem nonempty_iso_obj_tensor [L₂.Full] [L₂.Faithful]
    {P₁ : C₁} {P₂ : C₂} (θ : L₂.obj P₂ ≅ L₁.obj P₁) :
    Nonempty (P₂ ⊗ M ≅ (L₁ ⋙ R₂).obj (P₁ ⊗ N)) := by
  have h := adj₂.isIso_map_whiskerLeft P₂ s
  let f : L₂.obj (P₂ ⊗ M) ⟶ L₁.obj (P₁ ⊗ N) :=
    δ L₂ P₂ M ≫ L₂.obj P₂ ◁ s ≫ θ.hom ▷ L₁.obj N ≫ μ L₁ P₁ N
  have hf : IsIso (R₂.map f) := by
    simp only [f, Functor.map_comp]
    infer_instance
  have he : IsIso (adj₂.homEquiv _ _ f) := by
    rw [Adjunction.homEquiv_unit]
    infer_instance
  exact ⟨asIso (adj₂.homEquiv _ _ f)⟩

end Pair

section Unit

open Functor.LaxMonoidal Functor.OplaxMonoidal

variable {C W : Type*} [Category C] [Category W] [MonoidalCategory C] [MonoidalCategory W]
  {L : C ⥤ W} {R : W ⥤ C} [L.Monoidal] (adj : L ⊣ R)
  [∀ (K : C) (M : W), IsIso (adj.projectionMap K M)]

/-- If the projection formula holds for `L ⊣ R` and the unit at `𝟙` is an isomorphism, then so is
the unit at every object. -/
theorem isIso_unit_app_of_tensorUnit [IsIso (adj.unit.app (𝟙_ C))] (K : C) :
    IsIso (adj.unit.app K) := by
  have h : adj.unit.app (K ⊗ 𝟙_ C) =
      K ◁ adj.unit.app (𝟙_ C) ≫ adj.projectionMap K (L.obj (𝟙_ C)) ≫ R.map (μ L K (𝟙_ C)) := by
    apply (adj.homEquiv _ _).symm.injective
    simp only [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc, counit_naturality,
      map_projectionMap_comp_counit_assoc]
    dsimp only [Functor.id_obj, Functor.comp_obj]
    rw [left_triangle_components, ← δ_natural_right_assoc,
      ← MonoidalCategory.whiskerLeft_comp_assoc,
      left_triangle_components]
    simp
  have h' : IsIso (adj.unit.app (K ⊗ 𝟙_ C)) := by
    rw [h]
    infer_instance
  exact (NatTrans.isIso_app_iff_of_iso adj.unit (ρ_ K)).1 h'

end Unit

end CategoryTheory.Adjunction
