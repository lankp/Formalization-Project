/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Monoidal/InternalHomEvaluationBijection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Preliminaries.Categories.Monoidal.InvertibleObject

/-!
# The universal property of an internal Hom

Let `C` be a monoidal category. A morphism `c : H ⊗ K ⟶ M` exhibits `H` as an internal Hom from `K`
to `M` if the map `a ↦ a ▷ K ≫ c` from `Z ⟶ H` to `Z ⊗ K ⟶ M` is bijective for every object `Z`. Two
internal Homs from `K` to `M` are isomorphic, compatibly with the evaluations. If `L` is invertible
and `σ : (- ⊗ L) ⊗ K ≅ (- ⊗ K) ⊗ L` is a natural isomorphism, for instance that of a braiding, then
`σ_H ≫ c ▷ L` exhibits `H ⊗ L` as an internal Hom from `K` to `M ⊗ L`.

## Main definitions

* `CategoryTheory.MonoidalCategory.tensorRightComm`: the isomorphism `(- ⊗ L) ⊗ K ≅ (- ⊗ K) ⊗ L` of
  a braided category

## Main results

* `CategoryTheory.MonoidalCategory.exists_iso_whiskerRight_comp_of_tensorHomBijective`: two internal
  Homs from `K` to `M` are isomorphic
* `CategoryTheory.MonoidalCategory.isIso_of_whiskerRight_comp_of_tensorHomBijective`: a morphism of
  internal Homs that is compatible with the evaluations is an isomorphism
* `CategoryTheory.MonoidalCategory.tensorHomBijective_whiskerRight_of_isInvertible`: the internal
  Hom from `K` to `M ⊗ L`
* `CategoryTheory.MonoidalCategory.isIso_iff_of_tensorHomBijective_of_isInvertible`: the evaluation
  at `(K, M)` is an isomorphism if and only if that at `(K, M ⊗ L)` is

## References

* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

namespace CategoryTheory.MonoidalCategory

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C]

/-- Two internal Homs from `K` to `M` are isomorphic, compatibly with their evaluations. -/
theorem exists_iso_whiskerRight_comp_of_tensorHomBijective {K M H₁ H₂ : C}
    (c₁ : H₁ ⊗ K ⟶ M) (c₂ : H₂ ⊗ K ⟶ M)
    (h₁ : ∀ Z : C, Function.Bijective fun a : Z ⟶ H₁ ↦ a ▷ K ≫ c₁)
    (h₂ : ∀ Z : C, Function.Bijective fun a : Z ⟶ H₂ ↦ a ▷ K ≫ c₂) :
    ∃ e : H₁ ≅ H₂, e.hom ▷ K ≫ c₂ = c₁ := by
  obtain ⟨f, hf⟩ := (h₂ H₁).surjective c₁
  obtain ⟨g, hg⟩ := (h₁ H₂).surjective c₂
  have hf' : f ▷ K ≫ c₂ = c₁ := hf
  have hg' : g ▷ K ≫ c₁ = c₂ := hg
  refine ⟨⟨f, g, (h₁ H₁).injective ?_, (h₂ H₂).injective ?_⟩, hf'⟩
  · show (f ≫ g) ▷ K ≫ c₁ = (𝟙 H₁) ▷ K ≫ c₁
    rw [comp_whiskerRight, Category.assoc, hg', hf', id_whiskerRight, Category.id_comp]
  · show (g ≫ f) ▷ K ≫ c₂ = (𝟙 H₂) ▷ K ≫ c₂
    rw [comp_whiskerRight, Category.assoc, hf', hg', id_whiskerRight, Category.id_comp]

/-- A morphism between two internal Homs from `K` to `L` that is compatible with the evaluations is
an isomorphism. -/
theorem isIso_of_whiskerRight_comp_of_tensorHomBijective {K L I I' : C}
    {e : I ⊗ K ⟶ L} {e' : I' ⊗ K ⟶ L}
    (h : ∀ T : C, Function.Bijective fun g : T ⟶ I ↦ g ▷ K ≫ e)
    (h' : ∀ T : C, Function.Bijective fun g : T ⟶ I' ↦ g ▷ K ≫ e')
    (f : I ⟶ I') (hf : f ▷ K ≫ e' = e) : IsIso f := by
  obtain ⟨θ, hθ⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective e e' h h'
  have : f = θ.hom := (h' I).injective (hf.trans hθ.symm)
  rw [this]
  infer_instance

/-- Let `c₁` and `c₂` be the evaluations of two internal Homs from `K` to `M`. Then `c₁` is an
isomorphism if and only if `c₂` is. -/
theorem isIso_iff_of_tensorHomBijective {K M H₁ H₂ : C}
    (c₁ : H₁ ⊗ K ⟶ M) (c₂ : H₂ ⊗ K ⟶ M)
    (h₁ : ∀ Z : C, Function.Bijective fun a : Z ⟶ H₁ ↦ a ▷ K ≫ c₁)
    (h₂ : ∀ Z : C, Function.Bijective fun a : Z ⟶ H₂ ↦ a ▷ K ≫ c₂) :
    IsIso c₁ ↔ IsIso c₂ := by
  obtain ⟨e, he⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective c₁ c₂ h₁ h₂
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · rw [← he] at *
    exact IsIso.of_isIso_comp_left (e.hom ▷ K) c₂
  · rw [← he]
    infer_instance

/-- Let `H₁` and `H₂` be internal Homs from `K` to `K`, with evaluations `c₁` and `c₂`, and let
`aᵢ : 𝟙_ C ⟶ Hᵢ` satisfy `aᵢ ▷ K ≫ cᵢ = (λ_ K).hom`. Then `a₁` is an isomorphism if and only if `a₂`
is. -/
theorem isIso_iff_of_whiskerRight_comp_eq_leftUnitor {K H₁ H₂ : C}
    (c₁ : H₁ ⊗ K ⟶ K) (c₂ : H₂ ⊗ K ⟶ K)
    (h₁ : ∀ Z : C, Function.Bijective fun a : Z ⟶ H₁ ↦ a ▷ K ≫ c₁)
    (h₂ : ∀ Z : C, Function.Bijective fun a : Z ⟶ H₂ ↦ a ▷ K ≫ c₂)
    {a₁ : 𝟙_ C ⟶ H₁} {a₂ : 𝟙_ C ⟶ H₂}
    (ha₁ : a₁ ▷ K ≫ c₁ = (λ_ K).hom) (ha₂ : a₂ ▷ K ≫ c₂ = (λ_ K).hom) :
    IsIso a₁ ↔ IsIso a₂ := by
  obtain ⟨e, he⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective c₁ c₂ h₁ h₂
  have hcomp : a₁ ≫ e.hom = a₂ := by
    refine (h₂ (𝟙_ C)).injective ?_
    show (a₁ ≫ e.hom) ▷ K ≫ c₂ = a₂ ▷ K ≫ c₂
    rw [comp_whiskerRight, Category.assoc, he, ha₁, ha₂]
  refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
  · rw [← hcomp]; infer_instance
  · rw [← hcomp] at h
    exact IsIso.of_isIso_comp_right a₁ e.hom

/-- Let `H` be an internal Hom from `K` to `K` with evaluation `c`, and let `a : 𝟙_ C ⟶ H` satisfy
`a ▷ K ≫ c = (λ_ K).hom`. Then `a` is an isomorphism if and only if the left unitor exhibits `𝟙_ C`
as an internal Hom from `K` to `K`. -/
theorem isIso_iff_tensorHomBijective_tensorUnit {K H : C} (c : H ⊗ K ⟶ K)
    (hc : ∀ Z : C, Function.Bijective fun a : Z ⟶ H ↦ a ▷ K ≫ c)
    {a : 𝟙_ C ⟶ H} (ha : a ▷ K ≫ c = (λ_ K).hom) :
    IsIso a ↔ ∀ Z : C, Function.Bijective fun b : Z ⟶ 𝟙_ C ↦ b ▷ K ≫ (λ_ K).hom := by
  have hunit : (𝟙 (𝟙_ C)) ▷ K ≫ (λ_ K).hom = (λ_ K).hom := by
    rw [id_whiskerRight, Category.id_comp]
  refine ⟨fun h Z ↦ ?_, fun h ↦ ?_⟩
  · have hfac : (fun b : Z ⟶ 𝟙_ C ↦ b ▷ K ≫ (λ_ K).hom) =
        (fun x : Z ⟶ H ↦ x ▷ K ≫ c) ∘ (fun b : Z ⟶ 𝟙_ C ↦ b ≫ a) := by
      funext b
      simp only [Function.comp_apply, comp_whiskerRight, Category.assoc, ha]
    rw [hfac]
    refine (hc Z).comp ⟨fun b₁ b₂ hb ↦ ?_, fun x ↦ ⟨x ≫ inv a, by simp⟩⟩
    simpa using congrArg (fun g : Z ⟶ H ↦ g ≫ inv a) hb
  · rw [isIso_iff_of_whiskerRight_comp_eq_leftUnitor c (λ_ K).hom hc h ha hunit]
    infer_instance

/-- An internal hom is unchanged by an isomorphism of the target. -/
theorem tensorHomBijective_comp_iso {K M M' H : C} (c : H ⊗ K ⟶ M) (u : M ≅ M')
    (hc : ∀ Z : C, Function.Bijective fun a : Z ⟶ H ↦ a ▷ K ≫ c) (Z : C) :
    Function.Bijective fun a : Z ⟶ H ↦ a ▷ K ≫ (c ≫ u.hom) := by
  have he : (fun a : Z ⟶ H ↦ a ▷ K ≫ (c ≫ u.hom)) =
      (fun g : Z ⊗ K ⟶ M ↦ g ≫ u.hom) ∘ (fun a : Z ⟶ H ↦ a ▷ K ≫ c) := by
    funext a; simp
  rw [he]
  exact Function.Bijective.comp ⟨fun g₁ g₂ hg ↦ by
    simpa using congrArg (fun g : Z ⊗ K ⟶ M' ↦ g ≫ u.inv) hg,
    fun g ↦ ⟨g ≫ u.inv, by simp⟩⟩ (hc Z)

omit [MonoidalCategory C] in
/-- For an equivalence `F` and an isomorphism `u : W ≅ F.obj X`, the map `f ↦ u.hom ≫ F.map f` is
bijective. -/
private theorem bijective_comp_map {D : Type*} [Category* D] (F : C ⥤ D) [F.IsEquivalence]
    {W : D} {X : C} (u : W ≅ F.obj X) (Y : C) :
    Function.Bijective fun f : X ⟶ Y ↦ u.hom ≫ F.map f :=
  u.symm.homFromEquiv.bijective.comp ⟨F.map_injective, F.map_surjective⟩

/-- Let `c : H ⊗ K ⟶ M` exhibit `H` as an internal Hom from `K` to `M`, let `L` have a tensor
inverse, and let `σ : (- ⊗ L) ⊗ K ≅ (- ⊗ K) ⊗ L` be a natural isomorphism. Then `σ_H ≫ c ▷ L`
exhibits `H ⊗ L` as an internal Hom from `K` to `M ⊗ L`. -/
theorem tensorHomBijective_whiskerRight_of_hasInverse {K M H : C} (c : H ⊗ K ⟶ M)
    (hc : ∀ Z : C, Function.Bijective fun a : Z ⟶ H ↦ a ▷ K ≫ c)
    {L : C} (h : HasInverse L)
    (σ : tensorRight L ⋙ tensorRight K ≅ tensorRight K ⋙ tensorRight L) (Z : C) :
    Function.Bijective fun a : Z ⟶ H ⊗ L ↦ a ▷ K ≫ σ.hom.app H ≫ c ▷ L := by
  have : (tensorRight L).IsEquivalence := h.tensorRightEquivalence.isEquivalence_functor
  have U : ∀ W : C, W ≅ (W ⊗ h.inv) ⊗ L := fun W ↦
    h.tensorRightEquivalence.symm.unitIso.app W
  have hbij (W Y : C) : Function.Bijective fun f : W ⊗ h.inv ⟶ Y ↦ (U W).hom ≫ f ▷ L :=
    bijective_comp_map (tensorRight L) (U W) Y
  let τ : (Z ⊗ K) ⊗ h.inv ⟶ (Z ⊗ h.inv) ⊗ K :=
    (tensorRight L).preimage ((U (Z ⊗ K)).inv ≫ (U Z).hom ▷ K ≫ σ.hom.app (Z ⊗ h.inv))
  have hτ : τ ▷ L = (U (Z ⊗ K)).inv ≫ (U Z).hom ▷ K ≫ σ.hom.app (Z ⊗ h.inv) :=
    (tensorRight L).map_preimage _
  have : IsIso ((tensorRight L).map τ) := by
    rw [show (tensorRight L).map τ = _ from hτ]
    infer_instance
  have : IsIso τ := isIso_of_reflects_iso τ (tensorRight L)
  have key : (fun a : Z ⟶ H ⊗ L ↦ a ▷ K ≫ σ.hom.app H ≫ c ▷ L) ∘
        (fun f : Z ⊗ h.inv ⟶ H ↦ (U Z).hom ≫ f ▷ L) =
      (fun g : (Z ⊗ K) ⊗ h.inv ⟶ M ↦ (U (Z ⊗ K)).hom ≫ g ▷ L) ∘
        (fun g : (Z ⊗ h.inv) ⊗ K ⟶ M ↦ τ ≫ g) ∘
          (fun f : Z ⊗ h.inv ⟶ H ↦ f ▷ K ≫ c) := by
    funext f
    have hnat : (f ▷ L) ▷ K ≫ σ.hom.app H = σ.hom.app (Z ⊗ h.inv) ≫ (f ▷ K) ▷ L :=
      σ.hom.naturality f
    simp only [Function.comp_apply, comp_whiskerRight, Category.assoc, hτ,
      Iso.hom_inv_id_assoc]
    rw [reassoc_of% hnat]
  have hcomp : Function.Bijective
      ((fun a : Z ⟶ H ⊗ L ↦ a ▷ K ≫ σ.hom.app H ≫ c ▷ L) ∘
        (fun f : Z ⊗ h.inv ⟶ H ↦ (U Z).hom ≫ f ▷ L)) := by
    rw [key]
    exact (hbij (Z ⊗ K) M).comp ((asIso τ).symm.homFromEquiv.bijective.comp (hc (Z ⊗ h.inv)))
  exact (Function.Bijective.of_comp_iff _ (hbij Z H)).mp hcomp

section Braided

variable [BraidedCategory C]

/-- The natural isomorphism `(- ⊗ L) ⊗ K ≅ (- ⊗ K) ⊗ L` of a braided monoidal category: commute
`L` past `K` inside. -/
def tensorRightComm (L K : C) :
    tensorRight L ⋙ tensorRight K ≅ tensorRight K ⋙ tensorRight L :=
  (tensorRightTensor L K).symm ≪≫ (tensoringRight C).mapIso (β_ L K) ≪≫ tensorRightTensor K L

/-- In a braided monoidal category, let `c : H ⊗ K ⟶ M` exhibit `H` as an internal Hom from `K` to
`M` and let `L` be invertible. Then `H ⊗ L` is an internal Hom from `K` to `M ⊗ L`. -/
theorem tensorHomBijective_whiskerRight_of_isInvertible {K M H : C} (c : H ⊗ K ⟶ M)
    (hc : ∀ Z : C, Function.Bijective fun a : Z ⟶ H ↦ a ▷ K ≫ c)
    {L : C} (hL : IsInvertible L) (Z : C) :
    Function.Bijective fun a : Z ⟶ H ⊗ L ↦
      a ▷ K ≫ (tensorRightComm L K).hom.app H ≫ c ▷ L := by
  obtain ⟨h⟩ := hL
  exact tensorHomBijective_whiskerRight_of_hasInverse c hc h (tensorRightComm L K) Z

/-- In a braided monoidal category, let `L` be invertible and `M' ≅ M ⊗ L`. Then the evaluation at
`(K, M)` is an isomorphism if and only if that at `(K, M')` is. -/
theorem isIso_iff_of_tensorHomBijective_of_isInvertible {K M M' H H' L : C}
    (c : H ⊗ K ⟶ M) (c' : H' ⊗ K ⟶ M')
    (hc : ∀ Z : C, Function.Bijective fun a : Z ⟶ H ↦ a ▷ K ≫ c)
    (hc' : ∀ Z : C, Function.Bijective fun a : Z ⟶ H' ↦ a ▷ K ≫ c')
    (hL : IsInvertible L) (u : M ⊗ L ≅ M') :
    IsIso c' ↔ IsIso c := by
  have : (tensorRight L).IsEquivalence := by
    obtain ⟨h⟩ := hL
    exact h.tensorRightEquivalence.isEquivalence_functor
  rw [isIso_iff_of_tensorHomBijective c'
    (((tensorRightComm L K).hom.app H ≫ c ▷ L) ≫ u.hom) hc'
    (tensorHomBijective_comp_iso _ u
      (tensorHomBijective_whiskerRight_of_isInvertible c hc hL))]
  refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
  · have : IsIso ((tensorRightComm L K).hom.app H ≫ c ▷ L) :=
      IsIso.of_isIso_comp_right _ u.hom
    have : IsIso ((tensorRight L).map c) :=
      IsIso.of_isIso_comp_left ((tensorRightComm L K).hom.app H) (c ▷ L)
    exact isIso_of_reflects_iso c (tensorRight L)
  · infer_instance

end Braided

end CategoryTheory.MonoidalCategory

end
