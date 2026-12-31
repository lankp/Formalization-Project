/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Adjunction.CounitHomExt
public import Preliminaries.Categories.Monoidal.InternalHomEvaluationBijection
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorComparison

/-!
# Biduality morphisms in monoidal categories

The part of [GL26, Proposition 5.16] (`prop:ballard_quasi_perfect_involution`) that holds in every
symmetric monoidal category.  An internal Hom from `K` to `L` is an object `I` with an evaluation
`e : I ⊗ K ⟶ L` such that `g ↦ g ▷ K ≫ e` is bijective (the hypothesis shape of AxiomMath's
`Preliminaries.Categories.Monoidal.InternalHomEvaluationBijection`).  For internal Homs `(I₁, e₁)`
from `E` to `L` and `(I₂, e₂)` from `I₁` to `L`, the biduality morphism is the morphism `ν : E ⟶ I₂`
with `ν ▷ I₁ ≫ e₂ = β ≫ e₁`: the adjunct of the evaluation of `I₁` after the symmetry.

## Main results

* `bijective_twistEvaluation`, `bijective_twistBidual`: twisting internal Homs by a dualizable
  object, `𝐑𝓗om(P ⊗ M, ω) ≅ 𝐑𝓗om(M, ω) ⊗ P^∨` and `𝐑𝓗om(M ⊗ P^∨, ω) ≅ P ⊗ 𝐑𝓗om(M, ω)`.
* `whiskerRight_biduality_comp`: for `P` dualizable, `ν_E ⊗ P` followed by the isomorphisms
  `𝐑𝓗om(𝐑𝓗om(E, ω), ω) ⊗ P ≅ 𝐑𝓗om(P^∨ ⊗ 𝐑𝓗om(E, ω), ω) ≅ 𝐑𝓗om(𝐑𝓗om(E ⊗ P, ω), ω)` is the
  biduality morphism of `E ⊗ P`.
* `bijective_pushEvaluation`: a right adjoint `G` of a braided monoidal functor (`Rf_*`) carries
  internal Homs into `a 𝟙` to internal Homs into `𝟙`, for `G ⊣ a` and invertible projection maps,
  through the pairing `pushPairing` (the relative cup product).
* `map_biduality_comp`: `G` carries the biduality morphism of `M` to the biduality morphism of
  `G M`.
* `isIso_biduality_of_isIso`: if the biduality morphism is an isomorphism for one choice of the
  internal Homs, it is one for every choice.

## References

* [GL26], Proposition 5.16
* [Stacks Project, Tag 08JJ](https://stacks.math.columbia.edu/tag/08JJ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory CategoryTheory.Functor.LaxMonoidal
  CategoryTheory.Functor.OplaxMonoidal

namespace DCAG.RelativelyQuasiPerfect

universe v₁ v₂ u₁ u₂

/-! ### Internal Homs out of a dualizable object -/

section Dual

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- For an exact pairing `K ⊣ K'`, the evaluation `K' ⊗ K ⟶ 𝟙` exhibits `K'` as an internal Hom
from `K` to `𝟙`. -/
theorem bijective_whiskerRight_comp_evaluation (K K' : C) [ExactPairing K K'] (T : C) :
    Function.Bijective fun g : T ⟶ K' ↦ g ▷ K ≫ ε_ K K' := by
  have h : (fun g : T ⟶ K' ↦ g ▷ K ≫ ε_ K K') =
      (tensorRightHomEquiv T K K' (𝟙_ C)).symm ∘ fun g ↦ g ≫ (λ_ K').inv := by
    funext g
    simp only [Function.comp_apply, tensorRightHomEquiv, Equiv.coe_fn_symm_mk, comp_whiskerRight,
      Category.assoc]
    monoidal
  rw [h]
  exact (Equiv.bijective _).comp ⟨fun a b hab ↦ by simpa using congrArg (· ≫ (λ_ K').hom) hab,
    fun y ↦ ⟨y ≫ (λ_ K').hom, by simp⟩⟩

/-- For an exact pairing `K ⊣ K'`, morphisms `Z ⟶ K` are morphisms `K' ⊗ Z ⟶ 𝟙`, by
`x ↦ K' ◁ x ≫ ε`. -/
theorem bijective_whiskerLeft_comp_evaluation (K K' : C) [ExactPairing K K'] (Z : C) :
    Function.Bijective fun x : Z ⟶ K ↦ K' ◁ x ≫ ε_ K K' := by
  have h : (fun x : Z ⟶ K ↦ K' ◁ x ≫ ε_ K K') =
      (tensorLeftHomEquiv Z K K' (𝟙_ C)).symm ∘ fun x ↦ x ≫ (ρ_ K).inv := by
    funext x
    simp only [Function.comp_apply, tensorLeftHomEquiv, Equiv.coe_fn_symm_mk,
      MonoidalCategory.whiskerLeft_comp, Category.assoc]
    monoidal
  rw [h]
  exact (Equiv.bijective _).comp ⟨fun a b hab ↦ by simpa using congrArg (· ≫ (ρ_ K).hom) hab,
    fun y ↦ ⟨y ≫ (ρ_ K).hom, by simp⟩⟩

/-- The counit of `- ⊗ K ⊣ H` exhibits `H L` as an internal Hom from `K` to `L`. -/
theorem bijective_whiskerRight_comp_counit {K : C} {H : C ⥤ C} (adj : tensorRight K ⊣ H) (L T : C) :
    Function.Bijective fun g : T ⟶ H.obj L ↦ g ▷ K ≫ adj.counit.app L := by
  have h : (fun g : T ⟶ H.obj L ↦ g ▷ K ≫ adj.counit.app L) = (adj.homEquiv T L).symm := by
    funext g
    exact (adj.homEquiv_counit T L g).symm
  rw [h]
  exact (adj.homEquiv T L).symm.bijective

/-- The evaluation `(I ⊗ P') ⊗ (P ⊗ E) ⟶ L` obtained from `e : I ⊗ E ⟶ L` and the evaluation of the
exact pairing `P ⊣ P'`. -/
def twistEvaluation {E I L : C} (e : I ⊗ E ⟶ L) (P P' : C) [ExactPairing P P'] :
    (I ⊗ P') ⊗ (P ⊗ E) ⟶ L :=
  (α_ (I ⊗ P') P E).inv ≫ (tensorRightHomEquiv (I ⊗ P') P P' I).symm (𝟙 _) ▷ E ≫ e

/-- **Twisting an internal Hom by a dualizable object.**  If `e : I ⊗ E ⟶ L` exhibits `I` as an
internal Hom from `E` to `L` and `P ⊣ P'` is an exact pairing, then `I ⊗ P'` is an internal Hom
from `P ⊗ E` to `L`, with evaluation `twistEvaluation`. -/
theorem bijective_twistEvaluation {E I L : C} {e : I ⊗ E ⟶ L}
    (h : ∀ T : C, Function.Bijective fun g : T ⟶ I ↦ g ▷ E ≫ e) (P P' : C) [ExactPairing P P']
    (T : C) :
    Function.Bijective fun g : T ⟶ I ⊗ P' ↦ g ▷ (P ⊗ E) ≫ twistEvaluation e P P' := by
  have hf : (fun g : T ⟶ I ⊗ P' ↦ g ▷ (P ⊗ E) ≫ twistEvaluation e P P') =
      (fun w ↦ (α_ T P E).inv ≫ w) ∘ (fun g' : T ⊗ P ⟶ I ↦ g' ▷ E ≫ e) ∘
        (tensorRightHomEquiv T P P' I).symm := by
    funext g
    have h₁ := tensorRightHomEquiv_symm_naturality (Y := P) (Y' := P') (Z := I) g (𝟙 _)
    rw [Category.comp_id] at h₁
    simp only [Function.comp_apply, twistEvaluation, h₁, comp_whiskerRight, Category.assoc,
      associator_inv_naturality_left_assoc]
  rw [hf]
  refine Function.Bijective.comp ⟨fun a b hab ↦ ?_, fun y ↦ ⟨(α_ T P E).hom ≫ y, by simp⟩⟩
    ((h (T ⊗ P)).comp (Equiv.bijective _))
  simpa using congrArg (fun y ↦ (α_ T P E).hom ≫ y) hab

/-- **The twisted evaluation against a dual transpose** (a zigzag identity): for `u : P' ⊗ Z ⟶ E`
with transpose `v : Z ⟶ P ⊗ E` (`tensorLeftHomEquiv`), `(I ⊗ P') ◁ v` followed by the twisted
evaluation is `I ◁ u` followed by the evaluation, up to the associator. -/
theorem whiskerLeft_tensorLeftHomEquiv_twistEvaluation {E I L Z : C} (e : I ⊗ E ⟶ L)
    (P P' : C) [ExactPairing P P'] (u : P' ⊗ Z ⟶ E) :
    (I ⊗ P') ◁ tensorLeftHomEquiv Z P P' E u ≫ twistEvaluation e P P' =
      (α_ I P' Z).hom ≫ I ◁ u ≫ e := by
  have key : (I ⊗ P') ◁ tensorLeftHomEquiv Z P P' E u ≫ (α_ (I ⊗ P') P E).inv ≫
      (tensorRightHomEquiv (I ⊗ P') P P' I).symm (𝟙 _) ▷ E = (α_ I P' Z).hom ≫ I ◁ u := by
    simp only [tensorLeftHomEquiv, tensorRightHomEquiv, Equiv.coe_fn_mk, Equiv.coe_fn_symm_mk,
      id_whiskerRight, Category.id_comp]
    calc _ = 𝟙 _ ⊗≫ I ◁ P' ◁ η_ P P' ▷ Z ⊗≫
          (I ◁ (P' ⊗ P) ◁ u ≫ I ◁ ε_ P P' ▷ E) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ I ◁ (P' ◁ η_ P P' ⊗≫ ε_ P P' ▷ P') ▷ Z ⊗≫ I ◁ u := by
          rw [← whiskerLeft_comp, whisker_exchange]; monoidal
      _ = _ := by rw [ExactPairing.coevaluation_evaluation'']; monoidal
  rw [twistEvaluation, reassoc_of% key]

end Dual

/-! ### Internal Homs pushed forward along a right adjoint -/

section Transport

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] [BraidedCategory C] [BraidedCategory D] {F : C ⥤ D}
  [F.Braided] {G : D ⥤ C} (adj : F ⊣ G) {a : C ⥤ D} (adj' : G ⊣ a)

/-- The pairing `G I ⊗ G K ⟶ G (I ⊗ K)` of the right adjoint `G` of the monoidal functor `F`: the
projection map followed by `G` of the counit tensored with `K`. -/
def pushPairing (I K : D) : G.obj I ⊗ G.obj K ⟶ G.obj (I ⊗ K) :=
  MonoidalProjectionFormula.projectionFormulaMap adj K (G.obj I) ≫ G.map (adj.counit.app I ▷ K)

/-- `pushPairing` is the projection map followed by the counit. -/
theorem pushPairing_eq (I K : D) : pushPairing adj I K =
    MonoidalProjectionFormula.projectionFormulaMap adj K (G.obj I) ≫
      G.map (adj.counit.app I ▷ K) := rfl

/-- Let `g : Z ⟶ G I` be a morphism with adjoint `F Z ⟶ I`. The pairing `G I ⊗ G K ⟶ G (I ⊗ K)`,
composed with `g` in the first factor, is the projection map `Z ⊗ G K ⟶ G (F Z ⊗ K)` followed by `G`
of the adjoint of `g` tensored with `K`. -/
theorem whiskerRight_pushPairing {Z : C} {I : D} (g : Z ⟶ G.obj I) (K : D) :
    g ▷ G.obj K ≫ pushPairing adj I K =
      MonoidalProjectionFormula.projectionFormulaMap adj K Z ≫
        G.map ((F.map g ≫ adj.counit.app I) ▷ K) := by
  rw [pushPairing, MonoidalProjectionFormula.projectionFormulaMap_naturality_left_assoc,
    ← G.map_comp, comp_whiskerRight]

/-- Let `x : L ⟶ G K` be a morphism with adjoint `F L ⟶ K`. The pairing `G I ⊗ G K ⟶ G (I ⊗ K)`,
composed with `x` in the second factor, is the projection map `G I ⊗ L ⟶ G (I ⊗ F L)` followed by
`G` of `I` tensored with the adjoint of `x`. -/
@[reassoc]
theorem whiskerLeft_pushPairing (I : D) {L : C} {K : D} (x : L ⟶ G.obj K) :
    G.obj I ◁ x ≫ pushPairing adj I K =
      projectionMapRight adj I L ≫ G.map (I ◁ (F.map x ≫ adj.counit.app K)) := by
  apply DCAG.Adjunction.hom_ext_of_map_comp_counit adj
  simp only [pushPairing, Functor.map_comp, Category.assoc]
  rw [MonoidalProjectionFormula.counit_naturality' adj,
    MonoidalProjectionFormula.map_projectionFormulaMap_comp_counit_assoc]
  have hn : F.map (G.map (I ◁ (F.map x ≫ adj.counit.app K))) ≫ adj.counit.app (I ⊗ K) =
      adj.counit.app (I ⊗ F.obj L) ≫ I ◁ (F.map x ≫ adj.counit.app K) :=
    adj.counit.naturality (I ◁ (F.map x ≫ adj.counit.app K))
  rw [hn, map_projectionMapRight_comp_counit_assoc, ← δ_natural_right_assoc]
  congr 1
  rw [← MonoidalCategory.whiskerLeft_comp_assoc]
  exact whisker_exchange (adj.counit.app I) _

/-- **An internal Hom into `a 𝟙` is carried by `G` to an internal Hom into `𝟙`.**  If
`e : I ⊗ K ⟶ a 𝟙` exhibits `I` as an internal Hom from `K` to `a 𝟙` and the projection maps
`Z ⊗ G K ⟶ G (F Z ⊗ K)` are invertible, then `G I` is an internal Hom from `G K` to `𝟙`, with
evaluation `G I ⊗ G K ⟶ G (I ⊗ K) ⟶ G a 𝟙 ⟶ 𝟙`. -/
theorem bijective_pushEvaluation {I K : D} {e : I ⊗ K ⟶ a.obj (𝟙_ C)}
    (h : ∀ T : D, Function.Bijective fun g : T ⟶ I ↦ g ▷ K ≫ e)
    [∀ Z : C, IsIso (MonoidalProjectionFormula.projectionFormulaMap adj K Z)] (T : C) :
    Function.Bijective fun g : T ⟶ G.obj I ↦
      g ▷ G.obj K ≫ pushPairing adj I K ≫ G.map e ≫ adj'.counit.app (𝟙_ C) := by
  have hf : (fun g : T ⟶ G.obj I ↦
      g ▷ G.obj K ≫ pushPairing adj I K ≫ G.map e ≫ adj'.counit.app (𝟙_ C)) =
      (fun w ↦ MonoidalProjectionFormula.projectionFormulaMap adj K T ≫ w) ∘
        (adj'.homEquiv (F.obj T ⊗ K) (𝟙_ C)).symm ∘ (fun g₁ : F.obj T ⟶ I ↦ g₁ ▷ K ≫ e) ∘
          (adj.homEquiv T I).symm := by
    funext g
    simp only [Function.comp_apply, Adjunction.homEquiv_counit, ← Category.assoc,
      whiskerRight_pushPairing, Functor.map_comp]
  rw [hf]
  refine Function.Bijective.comp ⟨fun x y hxy ↦ ?_, fun y ↦ ⟨inv
    (MonoidalProjectionFormula.projectionFormulaMap adj K T) ≫ y, by simp⟩⟩
    ((Equiv.bijective _).comp ((h _).comp (Equiv.bijective _)))
  simpa using congrArg (fun w ↦ inv (MonoidalProjectionFormula.projectionFormulaMap adj K T) ≫ w)
    hxy

end Transport

/-! ### Biduality morphisms -/

section Square

variable {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [SymmetricCategory D]

omit [SymmetricCategory D] in
/-- The twisted evaluation is natural in the internal Hom `I`. -/
theorem whiskerRight_twistEvaluation {E I J L : D} (x : J ⟶ I) (e : I ⊗ E ⟶ L) (P P' : D)
    [ExactPairing P P'] :
    (x ▷ P') ▷ (P ⊗ E) ≫ twistEvaluation e P P' = twistEvaluation (x ▷ E ≫ e) P P' := by
  have h := tensorRightHomEquiv_symm_naturality (Y := P) (Y' := P') (Z := I) (x ▷ P') (𝟙 _)
  have h' : (tensorRightHomEquiv (J ⊗ P') P P' I).symm (x ▷ P') =
      (tensorRightHomEquiv (J ⊗ P') P P' J).symm (𝟙 _) ≫ x := by
    rw [Equiv.symm_apply_eq, tensorRightHomEquiv_naturality, Equiv.apply_symm_apply,
      Category.id_comp]
  rw [Category.comp_id, h'] at h
  simp only [twistEvaluation]
  rw [associator_inv_naturality_left_assoc, ← comp_whiskerRight_assoc, ← h,
    comp_whiskerRight_assoc]

/-- **The dual of a twist.**  If `e₂ : I₂ ⊗ I₁ ⟶ L` exhibits `I₂` as an internal Hom from `I₁` to
`L` and `P ⊣ P'` is an exact pairing, then `P ⊗ I₂` is an internal Hom from `I₁ ⊗ P'` to `L`. -/
theorem bijective_twistBidual {I₁ I₂ L : D} {e₂ : I₂ ⊗ I₁ ⟶ L}
    (he₂ : ∀ T : D, Function.Bijective fun g : T ⟶ I₂ ↦ g ▷ I₁ ≫ e₂) (P P' : D)
    [ExactPairing P P'] (T : D) :
    Function.Bijective fun x : T ⟶ P ⊗ I₂ ↦ x ▷ (I₁ ⊗ P') ≫ (β_ (P ⊗ I₂) (I₁ ⊗ P')).hom ≫
      twistEvaluation ((β_ I₁ I₂).hom ≫ e₂) P P' := by
  have hf : (fun x : T ⟶ P ⊗ I₂ ↦ x ▷ (I₁ ⊗ P') ≫ (β_ (P ⊗ I₂) (I₁ ⊗ P')).hom ≫
      twistEvaluation ((β_ I₁ I₂).hom ≫ e₂) P P') =
      (((β_ T (I₁ ⊗ P')) ≪≫ α_ I₁ P' T ≪≫ β_ I₁ (P' ⊗ T)).homFromEquiv.symm) ∘
        (fun u : P' ⊗ T ⟶ I₂ ↦ u ▷ I₁ ≫ e₂) ∘ (tensorLeftHomEquiv T P P' I₂).symm := by
    funext x
    obtain ⟨u, rfl⟩ := (tensorLeftHomEquiv T P P' I₂).surjective x
    rw [BraidedCategory.braiding_naturality_left_assoc,
      whiskerLeft_tensorLeftHomEquiv_twistEvaluation]
    simp
  rw [hf]
  exact (Equiv.bijective _).comp ((he₂ _).comp (Equiv.bijective _))

/-- **The biduality morphism of `E ⊗ P`** for a dualizable `P` ([GL26, proof of Proposition 5.16],
the first diagram).  Let `I₁`, `I₂`, `J₁`, `J₂` be internal Homs into `L` from `E`, `I₁`, `E ⊗ P`,
`J₁`, with evaluations `e₁`, `e₂`, `f₁`, `f₂`, and let `ν : E ⟶ I₂` and `ν' : E ⊗ P ⟶ J₂` be the
biduality morphisms.  Let `φ : J₁ ≅ P' ⊗ I₁` be the isomorphism `(E ⊗ P)^* ≅ P^∨ ⊗ E^*`,
`ψ : I₂ ⊗ P ≅ N` the inverse of `(P^∨ ⊗ I₁)^* ≅ I₁^* ⊗ P`, for an internal Hom `N` from `P' ⊗ I₁`
with evaluation `n`, and `δ : N ⟶ J₂` the morphism that `φ` induces.  Then `ν ▷ P ≫ ψ ≫ δ = ν'`. -/
theorem whiskerRight_biduality_comp {E I₁ I₂ J₁ J₂ N L : D} (P P' : D) [ExactPairing P' P]
    {e₁ : I₁ ⊗ E ⟶ L} {e₂ : I₂ ⊗ I₁ ⟶ L} {f₁ : J₁ ⊗ (E ⊗ P) ⟶ L} {f₂ : J₂ ⊗ J₁ ⟶ L}
    (hf₂ : ∀ T : D, Function.Bijective fun g : T ⟶ J₂ ↦ g ▷ J₁ ≫ f₂)
    {n : N ⊗ (P' ⊗ I₁) ⟶ L} (φ : J₁ ≅ P' ⊗ I₁)
    (hφ : φ.hom ▷ (E ⊗ P) ≫ (β_ (P' ⊗ I₁) (E ⊗ P)).hom ≫
      twistEvaluation ((β_ E I₁).hom ≫ e₁) P' P = f₁)
    (ψ : I₂ ⊗ P ≅ N) (hψ : ψ.hom ▷ (P' ⊗ I₁) ≫ n = twistEvaluation e₂ P' P)
    {δ : N ⟶ J₂} (hδ : δ ▷ J₁ ≫ f₂ = N ◁ φ.hom ≫ n)
    {ν : E ⟶ I₂} (hν : ν ▷ I₁ ≫ e₂ = (β_ E I₁).hom ≫ e₁)
    {ν' : E ⊗ P ⟶ J₂} (hν' : ν' ▷ J₁ ≫ f₂ = (β_ (E ⊗ P) J₁).hom ≫ f₁) :
    ν ▷ P ≫ ψ.hom ≫ δ = ν' := by
  apply (hf₂ _).1
  dsimp only
  rw [hν', comp_whiskerRight_assoc, comp_whiskerRight_assoc, hδ, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, hψ, whiskerRight_twistEvaluation, hν, ← hφ,
    ← BraidedCategory.braiding_naturality_right_assoc, SymmetricCategory.symmetry_assoc]

/-- **The biduality morphism does not depend on the internal Homs.**  Let `N`, `M` be internal Homs
into `L` from `K`, and `N₂`, `M₂` internal Homs into `L` from `N` and `M`.  If the biduality
morphism `c : K ⟶ M₂` is an isomorphism, then so is the biduality morphism `b : K ⟶ N₂`. -/
theorem isIso_biduality_of_isIso {K L N N₂ M M₂ : D} {n : N ⊗ K ⟶ L} {m : M ⊗ K ⟶ L}
    (hn : ∀ T : D, Function.Bijective fun g : T ⟶ N ↦ g ▷ K ≫ n)
    (hm : ∀ T : D, Function.Bijective fun g : T ⟶ M ↦ g ▷ K ≫ m) {n₂ : N₂ ⊗ N ⟶ L}
    {m₂ : M₂ ⊗ M ⟶ L} (hn₂ : ∀ T : D, Function.Bijective fun g : T ⟶ N₂ ↦ g ▷ N ≫ n₂)
    (hm₂ : ∀ T : D, Function.Bijective fun g : T ⟶ M₂ ↦ g ▷ M ≫ m₂) {b : K ⟶ N₂}
    (hb : b ▷ N ≫ n₂ = (β_ K N).hom ≫ n) {c : K ⟶ M₂} (hc : c ▷ M ≫ m₂ = (β_ K M).hom ≫ m)
    [IsIso c] : IsIso b := by
  obtain ⟨φ, hφ⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective n m hn hm
  have hn₂' (T : D) : Function.Bijective fun g : T ⟶ N₂ ↦ g ▷ M ≫ N₂ ◁ φ.inv ≫ n₂ := by
    have h : (fun g : T ⟶ N₂ ↦ g ▷ M ≫ N₂ ◁ φ.inv ≫ n₂) =
        (whiskerLeftIso T φ).homFromEquiv ∘ fun g : T ⟶ N₂ ↦ g ▷ N ≫ n₂ := by
      funext g
      simp [whisker_exchange_assoc]
    rw [h]
    exact (Equiv.bijective _).comp (hn₂ T)
  obtain ⟨ψ, hψ⟩ := exists_iso_whiskerRight_comp_of_tensorHomBijective _ m₂ hn₂' hm₂
  have h : b ≫ ψ.hom = c := by
    apply (hm₂ _).1
    dsimp only
    rw [comp_whiskerRight_assoc, hψ, ← whisker_exchange_assoc, hb, hc,
      BraidedCategory.braiding_naturality_right_assoc, ← hφ, ← comp_whiskerRight_assoc,
      φ.inv_hom_id, id_whiskerRight, Category.id_comp]
  rw [← (Iso.comp_inv_eq ψ).2 h.symm]
  infer_instance

end Square

section Push

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
  [MonoidalCategory C] [MonoidalCategory D] [SymmetricCategory C] [SymmetricCategory D] {F : C ⥤ D}
  [F.Braided] {G : D ⥤ C} (adj : F ⊣ G) {a : C ⥤ D} (adj' : G ⊣ a)

/-- The pairing `G I ⊗ G K ⟶ G (I ⊗ K)` is natural in `I`. -/
theorem pushPairing_naturality_left {I I' : D} (g : I ⟶ I') (K : D) :
    G.map g ▷ G.obj K ≫ pushPairing adj I' K = pushPairing adj I K ≫ G.map (g ▷ K) := by
  rw [whiskerRight_pushPairing, pushPairing, Category.assoc, ← G.map_comp, ← comp_whiskerRight]
  congr 3
  exact adj.counit.naturality g

/-- The pairing `G I ⊗ G K ⟶ G (I ⊗ K)` is compatible with the symmetries. -/
theorem pushPairing_braiding (I K : D) :
    pushPairing adj I K ≫ G.map (β_ I K).hom =
      (β_ (G.obj I) (G.obj K)).hom ≫ pushPairing adj K I := by
  have h := whiskerLeft_pushPairing adj K (𝟙 (G.obj I))
  rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, F.map_id, Category.id_comp] at h
  rw [h, pushPairing, projectionFormulaMap_eq]
  have hc : adj.counit.app I ▷ K ≫ (β_ I K).hom =
      (β_ (F.obj (G.obj I)) K).hom ≫ K ◁ adj.counit.app I :=
    BraidedCategory.braiding_naturality_left (adj.counit.app I) K
  simp only [Category.assoc, ← G.map_comp]
  rw [hc, Iso.inv_hom_id_assoc]

/-- **The pushforward of a biduality morphism is a biduality morphism** ([GL26, proof of
Proposition 5.16], the second diagram), for `F ⊣ G ⊣ a` with `F` braided monoidal.  Let `I₁`, `I₂`
be internal Homs into `a L` from `M`, `I₁` and `N`, `Q`, `N₂` internal Homs into `L` from `G M`,
`G I₁`, `N`, with evaluations `e₁`, `e₂`, `n`, `q`, `n₂`.  Let `η₁ : G I₁ ≅ N` and `η₂ : G I₂ ≅ Q`
be adjunct to the pairing `G I ⊗ G K ⟶ G (I ⊗ K)`, `G` of the evaluation and the counit of `G ⊣ a`,
and let `ζ : Q ⟶ N₂` be the morphism that `η₁⁻¹` induces.  If `ν : M ⟶ I₂`, `b : G M ⟶ N₂` are the
biduality morphisms, then `G ν ≫ η₂ ≫ ζ = b`. -/
theorem map_biduality_comp {M I₁ I₂ : D} {N Q N₂ : C} {L : C}
    {e₁ : I₁ ⊗ M ⟶ a.obj L} {e₂ : I₂ ⊗ I₁ ⟶ a.obj L}
    {n : N ⊗ G.obj M ⟶ L} {q : Q ⊗ G.obj I₁ ⟶ L} {n₂ : N₂ ⊗ N ⟶ L}
    (hn₂ : ∀ T : C, Function.Bijective fun g : T ⟶ N₂ ↦ g ▷ N ≫ n₂)
    {ν : M ⟶ I₂} (hν : ν ▷ I₁ ≫ e₂ = (β_ M I₁).hom ≫ e₁)
    (η₁ : G.obj I₁ ≅ N)
    (hη₁ : η₁.hom ▷ G.obj M ≫ n = pushPairing adj I₁ M ≫ G.map e₁ ≫ adj'.counit.app L)
    (η₂ : G.obj I₂ ≅ Q)
    (hη₂ : η₂.hom ▷ G.obj I₁ ≫ q = pushPairing adj I₂ I₁ ≫ G.map e₂ ≫ adj'.counit.app L)
    {ζ : Q ⟶ N₂} (hζ : ζ ▷ N ≫ n₂ = Q ◁ η₁.inv ≫ q)
    {b : G.obj M ⟶ N₂} (hb : b ▷ N ≫ n₂ = (β_ (G.obj M) N).hom ≫ n) :
    G.map ν ≫ η₂.hom ≫ ζ = b := by
  apply (hn₂ _).1
  dsimp only
  rw [hb, comp_whiskerRight_assoc, comp_whiskerRight_assoc, hζ, ← whisker_exchange_assoc,
    ← whisker_exchange_assoc, hη₂, ← Category.assoc (G.map ν ▷ _), pushPairing_naturality_left,
    Category.assoc, ← G.map_comp_assoc, hν, G.map_comp_assoc, ← Category.assoc (pushPairing _ _ _),
    pushPairing_braiding, Category.assoc, ← hη₁, BraidedCategory.braiding_naturality_right_assoc,
    ← comp_whiskerRight_assoc, η₁.inv_hom_id, id_whiskerRight, Category.id_comp]

end Push

end DCAG.RelativelyQuasiPerfect
