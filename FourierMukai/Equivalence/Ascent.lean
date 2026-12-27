/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.Calculus
public import FourierMukai.Equivalence.Generation

/-!
# Base change of full faithfulness along adjoint squares (GL26 §10, categorical part)

Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces* (GL26), §10.
Consider a square of categories

```
A  --Φ-->  B
t₁|        |t₂
A' --Φ'--> B'
```

with adjunctions `t₁ ⊣ u₁`, `t₂ ⊣ u₂` and a 2-cell `α : t₂ ∘ Φ ⟶ Φ' ∘ t₁` whose mate is
`β : Φ ∘ u₁ ⟶ u₂ ∘ Φ'` (GL26: `α^K` of Lemma 6.11 and `β^K` of Lemma 10.1, mates by Lemma 10.2).

## What is proved

* `app_comp_map_eq`: the Hom-set form of the mate relation (Lemma 7.4, `lem:morph_adj`): for
  `g : t₁ B₀ ⟶ X`, `α_{B₀} ≫ Φ'(g)` is the adjunct of `Φ(g^♭) ≫ β_X`.
* `bijective_map_of_mates`: if `α_{B₀}` and `β_X` are invertible and `Φ` is bijective on
  `Hom(B₀, u₁ X)`, then `Φ'` is bijective on `Hom(t₁ B₀, X)`.
* `isIso_mateEquiv_symm_of_isIso`: **the categorical content of Proposition 10.5**
  (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`): for adjunctions `Φ ⊣ R`,
  `Φ' ⊣ R'` and a 2-cell `α : t₁ ∘ R ⟶ R' ∘ t₂` whose mate `β` under `t_i ⊣ u_i` is invertible,
  the left mate `λ` of `α` under `Φ ⊣ R`, `Φ' ⊣ R'` is invertible: precomposition with
  `λ_E` is a composite of adjunction bijections and composition with `β` (`mateEquiv_symm_app_comp`,
  by Lemma 7.4 on Hom sets), so `λ_E` is invertible by the Yoneda lemma.
* `fullyFaithful_of_mates`, `isEquivalence_of_mates`: **the ascent step of Proposition 10.12**
  (`prop:ascending`): in pretriangulated categories, with `u₁` (resp. `u₁` and `u₂`) reflecting
  zero objects and `t_i` commuting with the shift, if `α` and `β` are invertible and `Φ` is fully
  faithful (resp. an equivalence), then so is `Φ'`.

## Proof of the ascent

Proof of Proposition 10.12.  The unit `η'` of any right adjoint `R'` of `Φ'` is tested on
the essential image of `t₁`, which detects zero because `u₁` reflects zero objects (the "first
fact"; GL26 Lemma 3.2 for `t₁` quasi-affine): for `A = t₁ B₀`, postcomposition with `η'_X` on
`Hom(A, X)` is `Φ'` on `Hom(t₁ B₀, X)` followed by the adjunction, and `Φ'` is bijective there by
`bijective_map_of_mates` (the "second fact", Lemma 7.4 (4)) because `Φ` is fully faithful.  For
equivalences the counit `ε'_Y` is tested on the essential image of `t₂`, which lies in the
essential image of `Φ'` when `Φ` is essentially surjective (`α` is invertible).

## References

* [GL26, Lemma 7.4]
* [GL26, Proposition 10.5]
* [GL26, Proposition 10.12]
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace FourierMukai.Equivalence

open FourierMukai.CategoricalPreliminaries

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

section Mates

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
  {Φ : A ⥤ B} {Φ' : A' ⥤ B'} {t₁ : A ⥤ A'} {u₁ : A' ⥤ A} {t₂ : B ⥤ B'} {u₂ : B' ⥤ B}
  (pp₁ : t₁ ⊣ u₁) (pp₂ : t₂ ⊣ u₂) (α : TwoSquare Φ t₁ t₂ Φ')

/-- **The mate relation on Hom sets** (GL26 Lemma 7.4, `lem:morph_adj`): for `g : t₁ B₀ ⟶ X`,
`α_{B₀} ≫ Φ'(g)` is the adjunct (under `t₂ ⊣ u₂`) of `Φ(g^♭) ≫ β_X`, where `g^♭ : B₀ ⟶ u₁ X` is
the adjunct of `g` and `β` the mate of `α`. -/
theorem app_comp_map_eq (B₀ : A) (X : A') (g : t₁.obj B₀ ⟶ X) :
    α.app B₀ ≫ Φ'.map g = (pp₂.homEquiv _ _).symm
      (Φ.map (pp₁.homEquiv _ _ g) ≫ (mateEquiv pp₁ pp₂ α).app X) := by
  rw [Adjunction.homEquiv_counit, Functor.map_comp, Category.assoc,
    mateEquiv_counit pp₁ pp₂ α X]
  have hn := α.naturality (pp₁.homEquiv _ _ g)
  simp only [Functor.comp_map] at hn
  rw [← Category.assoc, hn, Category.assoc, ← Φ'.map_comp]
  congr 2
  exact (Equiv.symm_apply_apply _ g).symm.trans (Adjunction.homEquiv_counit _ _ _ _)

/-- **Full faithfulness along an adjoint square, on one Hom set**: if `α_{B₀}` and `β_X` are
invertible and `Φ` is bijective on `Hom(B₀, u₁ X)`, then `Φ'` is bijective on `Hom(t₁ B₀, X)`. -/
theorem bijective_map_of_mates {B₀ : A} {X : A'} (hα : IsIso (α.app B₀))
    (hβ : IsIso ((mateEquiv pp₁ pp₂ α).app X))
    (hΦ : Function.Bijective (Φ.map : (B₀ ⟶ u₁.obj X) → _)) :
    Function.Bijective (Φ'.map : (t₁.obj B₀ ⟶ X) → _) := by
  have key : (Φ'.map : (t₁.obj B₀ ⟶ X) → _) =
      (fun k ↦ inv (α.app B₀) ≫ k) ∘ (pp₂.homEquiv _ _).symm ∘
        (fun k ↦ k ≫ (mateEquiv pp₁ pp₂ α).app X) ∘ Φ.map ∘ (pp₁.homEquiv _ _) := by
    funext g
    simp only [Function.comp_apply, ← app_comp_map_eq, IsIso.inv_hom_id_assoc]
  rw [key]
  refine Function.Bijective.comp ?_ ((pp₂.homEquiv _ _).symm.bijective.comp
    (Function.Bijective.comp ?_ (hΦ.comp (pp₁.homEquiv _ _).bijective)))
  · exact ⟨fun a b h ↦ (cancel_epi (inv (α.app B₀))).1 h, fun k ↦ ⟨α.app B₀ ≫ k, by simp⟩⟩
  · exact ⟨fun a b h ↦ (cancel_mono ((mateEquiv pp₁ pp₂ α).app X)).1 h,
      fun k ↦ ⟨k ≫ inv ((mateEquiv pp₁ pp₂ α).app X), by simp⟩⟩

end Mates

/-! ### Proposition 10.5, categorical form -/

section Proposition105

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] {B' : Type u₄} [Category.{v₄} B']
  {Φ : A ⥤ B} {R : B ⥤ A} {Φ' : A' ⥤ B'} {R' : B' ⥤ A'} {t₁ : A ⥤ A'} {u₁ : A' ⥤ A}
  {t₂ : B ⥤ B'} {u₂ : B' ⥤ B}

/-- The component of the left mate `λ` at `E` (GL26 Lemma 7.2, `lem:mates_bijection`): the composite
`Φ' t₁ E ⟶ Φ' t₁ R Φ E ⟶ Φ' R' t₂ Φ E ⟶ t₂ Φ E` of the unit of `Φ ⊣ R`, `α` and the counit of
`Φ' ⊣ R'`. -/
theorem mateEquiv_symm_app (adj : Φ ⊣ R) (adj' : Φ' ⊣ R') (α : TwoSquare R t₂ t₁ R') (E : A) :
    ((mateEquiv adj adj').symm α).app E = Φ'.map (t₁.map (adj.unit.app E)) ≫
      Φ'.map (α.app (Φ.obj E)) ≫ adj'.counit.app (t₂.obj (Φ.obj E)) := by
  simp [mateEquiv]

/-- **Precomposition with `λ_E`** (GL26, proof of Proposition 10.5, `eq:adjunctions`): for
`h : t₂ Φ E ⟶ X`, the morphism `λ_E ≫ h` is the image of `h` under
`Hom(t₂ Φ E, X) ≅ Hom(Φ E, u₂ X) ≅ Hom(E, R u₂ X) ⟶ Hom(E, u₁ R' X) ≅ Hom(t₁ E, R' X)
≅ Hom(Φ' t₁ E, X)`, where the third map is composition with `β_X` and the others are the
adjunctions. -/
theorem mateEquiv_symm_app_comp (adj : Φ ⊣ R) (adj' : Φ' ⊣ R') (pp₁ : t₁ ⊣ u₁) (pp₂ : t₂ ⊣ u₂)
    (α : TwoSquare R t₂ t₁ R') (E : A) (X : B') (h : t₂.obj (Φ.obj E) ⟶ X) :
    ((mateEquiv adj adj').symm α).app E ≫ h =
      (adj'.homEquiv _ _).symm ((pp₁.homEquiv _ _).symm
        (adj.homEquiv _ _ (pp₂.homEquiv _ _ h) ≫ (mateEquiv pp₂ pp₁ α).app X)) := by
  rw [Equiv.eq_symm_apply, Equiv.eq_symm_apply]
  -- the adjunct of `λ_E ≫ h` under `Φ' ⊣ R'`
  have h₁ : adj'.homEquiv _ _ (((mateEquiv adj adj').symm α).app E ≫ h) =
      t₁.map (adj.unit.app E) ≫ α.app (Φ.obj E) ≫ R'.map h := by
    rw [← Equiv.eq_symm_apply, Adjunction.homEquiv_counit, mateEquiv_symm_app]
    simp
  -- Lemma 7.4 on Hom sets, for the mates `α` and `β`
  have h₂ : HomLadder pp₂ pp₁ α (mateEquiv pp₂ pp₁ α) :=
    ((mate_eq_tfae pp₂ pp₁ α (mateEquiv pp₂ pp₁ α)).out 1 4).1 rfl
  calc pp₁.homEquiv _ _ (adj'.homEquiv _ _ (((mateEquiv adj adj').symm α).app E ≫ h))
    _ = adj.unit.app E ≫ pp₁.homEquiv (R.obj (Φ.obj E)) _ (α.app (Φ.obj E) ≫ R'.map h) := by
        rw [h₁]
        exact pp₁.homEquiv_naturality_left _ _
    _ = adj.unit.app E ≫ R.map (pp₂.homEquiv _ _ h) ≫ (mateEquiv pp₂ pp₁ α).app X := by
        rw [h₂]
    _ = _ := by rw [adj.homEquiv_unit, Category.assoc]

/-- **GL26 Proposition 10.5** (`prop:pullbacks_is_a_morphism_of_adjoint_integral_transforms`),
**categorical form**.  Let `Φ ⊣ R`, `Φ' ⊣ R'`, `t₁ ⊣ u₁`, `t₂ ⊣ u₂` and
`α : t₁ ∘ R ⟶ R' ∘ t₂` (GL26: `α^{K^r}`, Lemma 6.11 for `K^r`).  If the mate
`β = mateEquiv pp₂ pp₁ α : R ∘ u₂ ⟶ u₁ ∘ R'` of `α` under `t_i ⊣ u_i` is invertible (GL26:
`β^{K^r}`, Lemma 10.1, the mate by Lemma 10.2), then the left mate
`λ : Φ' ∘ t₁ ⟶ t₂ ∘ Φ` of `α` under `Φ ⊣ R`, `Φ' ⊣ R'` is invertible: precomposition with `λ_E` is
a composite of bijections (`mateEquiv_symm_app_comp`), so `λ_E` is an isomorphism by the Yoneda
lemma (Stacks 001P).  Invertibility of `α` alone would not suffice (GL26 Remark 10.6). -/
theorem isIso_mateEquiv_symm_of_isIso (adj : Φ ⊣ R) (adj' : Φ' ⊣ R') (pp₁ : t₁ ⊣ u₁)
    (pp₂ : t₂ ⊣ u₂) (α : TwoSquare R t₂ t₁ R') (hβ : IsIso (mateEquiv pp₂ pp₁ α)) :
    IsIso ((mateEquiv adj adj').symm α) := by
  have hiso : ∀ E, IsIso (((mateEquiv adj adj').symm α).app E) := fun E ↦ by
    refine (isIso_iff_coyoneda_map_bijective _).2 fun X ↦ ?_
    have hβX : IsIso ((mateEquiv pp₂ pp₁ α).app X) := NatIso.isIso_app_of_isIso _ X
    have hb : Function.Bijective
        fun k : E ⟶ R.obj (u₂.obj X) ↦ k ≫ (mateEquiv pp₂ pp₁ α).app X :=
      (isIso_iff_yoneda_map_bijective _).1 hβX E
    rw [funext (mateEquiv_symm_app_comp adj adj' pp₁ pp₂ α E X)]
    exact (adj'.homEquiv _ _).symm.bijective.comp ((pp₁.homEquiv _ _).symm.bijective.comp
      (hb.comp ((adj.homEquiv _ _).bijective.comp (pp₂.homEquiv _ _).bijective)))
  exact NatIso.isIso_of_isIso_app _

end Proposition105

/-! ### Ascent of full faithfulness and of equivalences -/

section Ascent

variable {A : Type u₁} [Category.{v₁} A] {B : Type u₂} [Category.{v₂} B]
  {A' : Type u₃} [Category.{v₃} A'] [Preadditive A'] [HasZeroObject A'] [HasShift A' ℤ]
  [∀ n : ℤ, (shiftFunctor A' n).Additive] [Pretriangulated A']
  {B' : Type u₄} [Category.{v₄} B'] [Preadditive B'] [HasZeroObject B'] [HasShift B' ℤ]
  [∀ n : ℤ, (shiftFunctor B' n).Additive] [Pretriangulated B']
  [HasShift A ℤ] [HasShift B ℤ]
  {Φ : A ⥤ B} {Φ' : A' ⥤ B'} {t₁ : A ⥤ A'} {u₁ : A' ⥤ A} {t₂ : B ⥤ B'} {u₂ : B' ⥤ B}
  [t₁.CommShift ℤ] [t₂.CommShift ℤ]
  (pp₁ : t₁ ⊣ u₁) (pp₂ : t₂ ⊣ u₂) (α : TwoSquare Φ t₁ t₂ Φ')

omit [Preadditive A'] [HasZeroObject A'] [∀ n : ℤ, (shiftFunctor A' n).Additive]
  [Pretriangulated A'] in
/-- The essential image of a functor commuting with the shift is stable under the shift. -/
theorem essImage_isStableUnderShift (F : A ⥤ A') [F.CommShift ℤ] :
    F.essImage.IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨fun _ ⟨Y, ⟨e⟩⟩ ↦
    ⟨Y⟦n⟧, ⟨(F.commShiftIso n).app Y ≪≫ (shiftFunctor A' n).mapIso e⟩⟩⟩

omit [HasZeroObject A'] [HasShift A' ℤ] [∀ n : ℤ, (shiftFunctor A' n).Additive]
  [Pretriangulated A'] [HasShift A ℤ] [t₁.CommShift ℤ] in
include pp₁ in
/-- If the right adjoint `u₁` of `t₁` reflects zero objects, the essential image of `t₁` detects
zero: an object receiving only zero morphisms from it is zero. -/
theorem isZero_of_forall_essImage [Preadditive A] [t₁.Additive]
    (hcons : ∀ Y : A', IsZero (u₁.obj Y) → IsZero Y) {Y : A'}
    (h : ∀ X : A', t₁.essImage X → ∀ a : X ⟶ Y, a = 0) : IsZero Y := by
  have : u₁.Additive := pp₁.right_adjoint_additive
  refine hcons Y ?_
  rw [IsZero.iff_id_eq_zero]
  have h0 := h _ (t₁.obj_mem_essImage (u₁.obj Y)) (pp₁.counit.app Y)
  have : 𝟙 (u₁.obj Y) = pp₁.homEquiv _ _ (pp₁.counit.app Y) := by
    rw [Adjunction.homEquiv_unit, pp₁.right_triangle_components]
  rw [this, h0, Adjunction.homEquiv_unit, Functor.map_zero, comp_zero]

omit [HasZeroObject A'] [∀ n : ℤ, (shiftFunctor A' n).Additive] [Pretriangulated A'] in
/-- Precomposition with an isomorphism is bijective. -/
theorem bijective_precomp_iso {C : Type*} [Category C] {X Y : C} (e : X ≅ Y) (Z : C) :
    Function.Bijective (fun a : Y ⟶ Z ↦ e.hom ≫ a) :=
  ⟨fun a b h ↦ (cancel_epi e.hom).1 h, fun k ↦ ⟨e.inv ≫ k, by simp⟩⟩

omit [Preadditive B'] [HasZeroObject B'] [HasShift B' ℤ] [∀ n : ℤ, (shiftFunctor B' n).Additive]
  [Pretriangulated B'] [HasShift B ℤ] [t₂.CommShift ℤ] in
include pp₁ pp₂ in
/-- **Ascent of full faithfulness** (the ascent step of GL26 Proposition 10.12, `prop:ascending`,
for "fully faithful"; module docstring).  If `α` and its mate `β` are invertible, `u₁` reflects
zero objects and `Φ` is fully faithful, then `Φ'` is fully faithful, for any right adjoint `R'` of
`Φ'`: its unit is invertible, by the criterion
`ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero` on the essential image of `t₁`. -/
theorem fullyFaithful_of_mates [Preadditive A] [t₁.Additive]
    (hα : ∀ B₀, IsIso (α.app B₀)) (hβ : ∀ X, IsIso ((mateEquiv pp₁ pp₂ α).app X))
    (hcons : ∀ Y : A', IsZero (u₁.obj Y) → IsZero Y) {R' : B' ⥤ A'} (adj' : Φ' ⊣ R')
    [Φ.Full] [Φ.Faithful] : Φ'.Full ∧ Φ'.Faithful := by
  have := essImage_isStableUnderShift t₁
  have hη : ∀ X, IsIso (adj'.unit.app X) := fun X ↦ by
    refine CategoricalPreliminaries.ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero
      (P := t₁.essImage)
      (fun _ hY ↦ isZero_of_forall_essImage pp₁ hcons fun _ hX a ↦ hY a hX)
      (adj'.unit.app X : X ⟶ R'.obj (Φ'.obj X)) fun A ⟨B₀, ⟨e⟩⟩ ↦ ?_
    have hb := bijective_map_of_mates pp₁ pp₂ α (hα B₀) (hβ X)
      ((Functor.FullyFaithful.ofFullyFaithful Φ).map_bijective _ _)
    have key : (fun a : A ⟶ X ↦ a ≫ (adj'.unit.app X : X ⟶ R'.obj (Φ'.obj X))) =
        adj'.homEquiv _ _ ∘ (fun k ↦ Φ'.map e.inv ≫ k) ∘ Φ'.map ∘ (fun a ↦ e.hom ≫ a) := by
      funext a
      simp [Adjunction.homEquiv_unit, ← Φ'.map_comp_assoc]
    exact (congrArg Function.Bijective key).mpr ((adj'.homEquiv _ _).bijective.comp
      ((bijective_precomp_iso (Φ'.mapIso e.symm) _).comp
        (hb.comp (bijective_precomp_iso e X))))
  have : IsIso adj'.unit := NatIso.isIso_of_isIso_app _
  exact ⟨adj'.fullyFaithfulLOfIsIsoUnit.full, adj'.fullyFaithfulLOfIsIsoUnit.faithful⟩

include pp₁ pp₂ in
/-- **Ascent of equivalences** (the ascent step of GL26 Proposition 10.12, `prop:ascending`, for
"an equivalence"; module docstring).  If `α` and its mate `β` are invertible, `u₁` and `u₂`
reflect zero objects and `Φ` is an equivalence, then `Φ'` is an equivalence: it is fully faithful
(`fullyFaithful_of_mates`), and the counit of `Φ' ⊣ R'` is invertible by the criterion
`ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero` on the essential image of `t₂`, which
lies in the essential image of `Φ'` (`t₂ Φ ≅ Φ' t₁` through `α`). -/
theorem isEquivalence_of_mates [Preadditive A] [t₁.Additive] [Preadditive B] [t₂.Additive]
    (hα : ∀ B₀, IsIso (α.app B₀)) (hβ : ∀ X, IsIso ((mateEquiv pp₁ pp₂ α).app X))
    (hcons₁ : ∀ Y : A', IsZero (u₁.obj Y) → IsZero Y)
    (hcons₂ : ∀ Y : B', IsZero (u₂.obj Y) → IsZero Y) {R' : B' ⥤ A'} (adj' : Φ' ⊣ R')
    [Φ.IsEquivalence] : Φ'.IsEquivalence := by
  obtain ⟨_, _⟩ := fullyFaithful_of_mates pp₁ pp₂ α hα hβ hcons₁ adj'
  have hη : IsIso adj'.unit := adj'.unit_isIso_of_L_fully_faithful
  have := essImage_isStableUnderShift t₂
  have hε : ∀ Y, IsIso (adj'.counit.app Y) := fun Y ↦ by
    refine CategoricalPreliminaries.ObjectProperty.isIso_of_postcomp_bijective_of_detectsZero
      (P := t₂.essImage)
      (fun _ hY ↦ isZero_of_forall_essImage pp₂ hcons₂ fun _ hX a ↦ hY a hX) (adj'.counit.app Y)
      fun A ⟨B₁, ⟨e⟩⟩ ↦ ?_
    let A₀ := Φ.objPreimage B₁
    let e' : Φ'.obj (t₁.obj A₀) ≅ A :=
      (asIso (α.app A₀)).symm ≪≫ t₂.mapIso (Φ.objObjPreimageIso B₁) ≪≫ e
    have key : (fun a : A ⟶ Φ'.obj (R'.obj Y) ↦ a ≫ adj'.counit.app Y) =
        (fun k ↦ e'.inv ≫ k) ∘ (adj'.homEquiv _ _).symm ∘
          (Functor.FullyFaithful.ofFullyFaithful Φ').preimage ∘ (fun a ↦ e'.hom ≫ a) := by
      funext a
      simp [Adjunction.homEquiv_counit]
    exact (congrArg Function.Bijective key).mpr
      ((bijective_precomp_iso e'.symm _).comp ((adj'.homEquiv _ _).symm.bijective.comp
        ((Functor.FullyFaithful.ofFullyFaithful Φ').homEquiv.symm.bijective.comp
          (bijective_precomp_iso e' _))))
  exact adj'.toEquivalence.isEquivalence_functor

end Ascent

end FourierMukai.Equivalence
