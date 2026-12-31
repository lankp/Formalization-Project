/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/
InternalHomPullbackProjectionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.LocallyCartesianClosed.Over
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackLocality
public import Preliminaries.CohomologyOnSites.DerivedTensor.ProjectionFormula
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.ModulesOnSites.LocallyRingedSites.Morphisms
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSite
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Sites.Localization.RingedSiteMorphismLocalization
public import Preliminaries.ModulesOnSites.ToposThickening.PushforwardComparison.Basic
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Base change for the projection morphism of a functor with a left adjoint

Let `P` be a functor between categories with internal hom and tensor product, with left adjoint `L`.
The projection morphisms `L(W ⊗ P A) ⟶ L W ⊗ A` are isomorphisms if and only if `P` commutes with
the internal homs out of `A`. They are compatible with base change along a square of functors.

## Main definitions

* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.IsMateOf`: a transformation is the mate of
  another one.

## Main results

* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.isIso_projectionMap_of_isIso_homComparison`:
  the criterion.
* `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.projectionMap_baseChange`,
  `DCAG.Cohomology.DerivedInternalHomPullback.Transpose.isIso_map_projectionMap_of_baseChange`: the
  base change.
-/

@[expose] public noncomputable section

open CategoryTheory Opposite
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.DerivedInternalHomPullback.Transpose

section Converse

variable {D₁ D₂ : Type*} [Category D₁] [Category D₂]
  (P : D₁ ⥤ D₂) (H₁ : D₁ᵒᵖ ⥤ D₁ ⥤ D₁) (H₂ : D₂ᵒᵖ ⥤ D₂ ⥤ D₂)
  (T₁ : D₁ × D₁ ⥤ D₁) (T₂ : D₂ × D₂ ⥤ D₂)
  (e₁ : ∀ A B C : D₁, (A ⟶ (H₁.obj (op B)).obj C) ≃ (T₁.obj (A, B) ⟶ C))
  (e₂ : ∀ A B C : D₂, (A ⟶ (H₂.obj (op B)).obj C) ≃ (T₂.obj (A, B) ⟶ C))
  (m : T₁ ⋙ P ≅ P.prod P ⋙ T₂)
  {L : D₂ ⥤ D₁} (adj : L ⊣ P)

/-- If the comparison `P H(A, B) ⟶ H(P A, P B)` is an isomorphism for every `B`, then
`L(W ⊗ P A) ⟶ L W ⊗ A` is an isomorphism for every `W`. -/
theorem isIso_projectionMap_of_isIso_homComparison
    (hnat₁ : TensorHomEquivNaturalLeft H₁ T₁ e₁) (hnat₂ : TensorHomEquivNaturalLeft H₂ T₂ e₂)
    (A : D₁) (hc : ∀ B : D₁, IsIso (homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m A B)) (W : D₂) :
    IsIso (projectionMap P T₁ T₂ m adj W A) := by
  refine isIso_of_coyoneda_map_bijective _ fun B ↦ ?_
  have hf : (fun k : T₁.obj (L.obj W, A) ⟶ B ↦ projectionMap P T₁ T₂ m adj W A ≫ k) =
      (adj.homEquiv _ _).symm ∘ (e₂ W (P.obj A) (P.obj B)) ∘
        (fun g ↦ g ≫ homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m A B) ∘
          (adj.homEquiv W ((H₁.obj (op A)).obj B)) ∘ (e₁ (L.obj W) A B).symm := by
    funext k
    simp only [Function.comp_apply]
    rw [homEquiv_symm_e₂_comp_homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m adj hnat₁ hnat₂ A B W,
      Equiv.symm_apply_apply, Equiv.apply_symm_apply]
  rw [hf]
  have := hc B
  refine (adj.homEquiv _ _).symm.bijective.comp ((e₂ _ _ _).bijective.comp
    (Function.Bijective.comp ?_ ((adj.homEquiv _ _).bijective.comp (e₁ _ _ _).symm.bijective)))
  exact ⟨fun g g' h ↦ (cancel_mono _).1 h,
    fun g ↦ ⟨g ≫ inv (homComparison P H₁ H₂ T₁ T₂ e₁ e₂ m A B), by simp⟩⟩

end Converse

section BaseChange

variable {DZ DU DT DT' : Type*} {cZ : Category DZ} {cU : Category DU} {cT : Category DT}
  {cT' : Category DT'}
  {Pu : DZ ⥤ DU} {Lu : DU ⥤ DZ} (adju : Lu ⊣ Pu)
  {Pu' : DT ⥤ DT'} {Lu' : DT' ⥤ DT} (adju' : Lu' ⊣ Pu')
  (Pt : DZ ⥤ DT) (Pt' : DU ⥤ DT') (σ : Pu ⋙ Pt' ≅ Pt ⋙ Pu')
  (TZ : DZ × DZ ⥤ DZ) (TU : DU × DU ⥤ DU) (TT : DT × DT ⥤ DT) (TT' : DT' × DT' ⥤ DT')
  (mu : TZ ⋙ Pu ≅ Pu.prod Pu ⋙ TU) (mu' : TT ⋙ Pu' ≅ Pu'.prod Pu' ⋙ TT')
  (mt : TZ ⋙ Pt ≅ Pt.prod Pt ⋙ TT) (mt' : TU ⋙ Pt' ≅ Pt'.prod Pt' ⋙ TT')
  (β : Pt' ⋙ Lu' ⟶ Lu ⋙ Pt)

/-- The condition that `β` is the mate of `σ`: at each `W`, it corresponds to the unit of `Lu ⊣ Pu`
followed by `σ`. -/
def IsMateOf : Prop :=
  ∀ W : DU, β.app W = Lu'.map (Pt'.map (adju.unit.app W) ≫ σ.hom.app (Lu.obj W)) ≫
    adju'.counit.app (Pt.obj (Lu.obj W))

/-- If `β` is the mate of `σ`, then the unit followed by the image of `β` is the image of the unit
followed by `σ`. -/
theorem unit_comp_map_eq_of_eq_mate (hβ : IsMateOf adju adju' Pt Pt' σ β) (W : DU) :
    adju'.unit.app (Pt'.obj W) ≫ Pu'.map (β.app W) =
      Pt'.map (adju.unit.app W) ≫ σ.hom.app (Lu.obj W) := by
  have h := (adju'.homEquiv _ _).apply_symm_apply
    (Pt'.map (adju.unit.app W) ≫ σ.hom.app (Lu.obj W))
  rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_counit] at h
  rwa [hβ W]

/-- The compatibility of the four comparisons around the square, solved for the comparison
along `Pu` read backwards. -/
theorem map_inv_comp_square_comp_map
    (hsq : ∀ M N : DZ, Pt'.map (mu.hom.app (M, N)) ≫ mt'.hom.app (Pu.obj M, Pu.obj N) ≫
        TT'.map (σ.hom.app M ×ₘ σ.hom.app N) =
      σ.hom.app (TZ.obj (M, N)) ≫ Pu'.map (mt.hom.app (M, N)) ≫
        mu'.hom.app (Pt.obj M, Pt.obj N))
    (M N : DZ) :
    Pt'.map (mu.inv.app (M, N)) ≫ σ.hom.app (TZ.obj (M, N)) ≫ Pu'.map (mt.hom.app (M, N)) =
      mt'.hom.app (Pu.obj M, Pu.obj N) ≫ TT'.map (σ.hom.app M ×ₘ σ.hom.app N) ≫
        mu'.inv.app (Pt.obj M, Pt.obj N) := by
  rw [← cancel_epi (Pt'.map (mu.hom.app (M, N))), ← Pt'.map_comp_assoc, Iso.hom_inv_id_app,
    Pt'.map_id, Category.id_comp, reassoc_of% (hsq M N)]
  simp

/-- Composing the images of two product morphisms under a bifunctor. -/
@[reassoc]
theorem map_prod_comp_map_prod {C D E : Type*} [Category C] [Category D] [Category E]
    (F : C × D ⥤ E) {a a' a'' : C} {b b' b'' : D} (f : a ⟶ a') (f' : a' ⟶ a'') (g : b ⟶ b')
    (g' : b' ⟶ b'') : F.map (f ×ₘ g) ≫ F.map (f' ×ₘ g') = F.map ((f ≫ f') ×ₘ (g ≫ g')) :=
  (F.map_comp _ _).symm

/-- The morphism that corresponds to `β` followed by the image under `Pt` of the projection morphism
of `Pu`. -/
private theorem homEquiv_comp_map_projectionMap
    (hβ : ∀ W : DU, adju'.unit.app (Pt'.obj W) ≫ Pu'.map (β.app W) =
      Pt'.map (adju.unit.app W) ≫ σ.hom.app (Lu.obj W))
    (hsq : ∀ M N : DZ, Pt'.map (mu.hom.app (M, N)) ≫ mt'.hom.app (Pu.obj M, Pu.obj N) ≫
        TT'.map (σ.hom.app M ×ₘ σ.hom.app N) =
      σ.hom.app (TZ.obj (M, N)) ≫ Pu'.map (mt.hom.app (M, N)) ≫
        mu'.hom.app (Pt.obj M, Pt.obj N))
    (W : DU) (A : DZ) :
    adju'.homEquiv _ _ (β.app (TU.obj (W, Pu.obj A)) ≫
      Pt.map (projectionMap Pu TZ TU mu adju W A) ≫ mt.hom.app (Lu.obj W, A)) =
      Pt'.map (TU.map (adju.unit.app W ×ₘ 𝟙 (Pu.obj A))) ≫
        mt'.hom.app (Pu.obj (Lu.obj W), Pu.obj A) ≫
          TT'.map (σ.hom.app (Lu.obj W) ×ₘ σ.hom.app A) ≫
            mu'.inv.app (Pt.obj (Lu.obj W), Pt.obj A) := by
  have hσ := σ.hom.naturality (projectionMap Pu TZ TU mu adju W A)
  dsimp only [Functor.comp_map] at hσ
  rw [Adjunction.homEquiv_unit, Functor.map_comp, Functor.map_comp,
    reassoc_of% (hβ (TU.obj (W, Pu.obj A))), ← reassoc_of% hσ, ← Pt'.map_comp_assoc,
    unit_comp_map_projectionMap, Pt'.map_comp, Category.assoc,
    map_inv_comp_square_comp_map Pt Pt' σ TZ TU TT TT' mu mu' mt mt' hsq]

/-- Let `Lu ⊣ Pu` and `Lu' ⊣ Pu'` be adjunctions, and `σ : Pu ⋙ Pt' ≅ Pt ⋙ Pu'` an isomorphism with
mate `β` that is compatible with tensor products. Then `β` followed by the image under `Pt` of the
projection morphism of `Pu` is the projection morphism of `Pu'` followed by `β`. -/
theorem projectionMap_baseChange
    (hβ : ∀ W : DU, adju'.unit.app (Pt'.obj W) ≫ Pu'.map (β.app W) =
      Pt'.map (adju.unit.app W) ≫ σ.hom.app (Lu.obj W))
    (hsq : ∀ M N : DZ, Pt'.map (mu.hom.app (M, N)) ≫ mt'.hom.app (Pu.obj M, Pu.obj N) ≫
        TT'.map (σ.hom.app M ×ₘ σ.hom.app N) =
      σ.hom.app (TZ.obj (M, N)) ≫ Pu'.map (mt.hom.app (M, N)) ≫
        mu'.hom.app (Pt.obj M, Pt.obj N))
    (W : DU) (A : DZ) :
    β.app (TU.obj (W, Pu.obj A)) ≫ Pt.map (projectionMap Pu TZ TU mu adju W A) ≫
        mt.hom.app (Lu.obj W, A) =
      Lu'.map (mt'.hom.app (W, Pu.obj A) ≫ TT'.map (𝟙 (Pt'.obj W) ×ₘ σ.hom.app A)) ≫
        projectionMap Pu' TT TT' mu' adju' (Pt'.obj W) (Pt.obj A) ≫
          TT.map (β.app W ×ₘ 𝟙 (Pt.obj A)) := by
  apply (adju'.homEquiv _ _).injective
  have hn := mu'.inv.naturality (β.app W ×ₘ 𝟙 (Pt.obj A))
  dsimp only [Functor.comp_map, Functor.prod_map] at hn
  rw [Pu'.map_id] at hn
  have hr : adju'.homEquiv _ _
      (Lu'.map (mt'.hom.app (W, Pu.obj A) ≫ TT'.map (𝟙 (Pt'.obj W) ×ₘ σ.hom.app A)) ≫
        projectionMap Pu' TT TT' mu' adju' (Pt'.obj W) (Pt.obj A) ≫
          TT.map (β.app W ×ₘ 𝟙 (Pt.obj A))) =
      mt'.hom.app (W, Pu.obj A) ≫
        TT'.map ((Pt'.map (adju.unit.app W) ≫ σ.hom.app (Lu.obj W)) ×ₘ σ.hom.app A) ≫
          mu'.inv.app (Pt.obj (Lu.obj W), Pt.obj A) := by
    rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
      Adjunction.homEquiv_unit]
    dsimp only [Functor.comp_obj]
    rw [unit_comp_map_projectionMap]
    simp only [Category.assoc]
    dsimp only [Functor.comp_obj] at hn
    rw [← hn, map_prod_comp_map_prod_assoc, map_prod_comp_map_prod_assoc]
    simp only [Category.id_comp, Category.comp_id]
    rw [hβ W]
  refine (homEquiv_comp_map_projectionMap adju adju' Pt Pt' σ TZ TU TT TT' mu mu' mt mt' β hβ hsq
    W A).trans (Eq.trans ?_ hr.symm)
  have hm := mt'.hom.naturality (adju.unit.app W ×ₘ 𝟙 (Pu.obj A))
  dsimp only [Functor.comp_map, Functor.prod_map] at hm
  rw [Pt'.map_id] at hm
  rw [reassoc_of% hm, map_prod_comp_map_prod_assoc]
  simp only [Category.id_comp]

/-- In the situation of `projectionMap_baseChange`, suppose that `β` is an isomorphism at `W` and at
`W ⊗ Pu A`, and that the projection morphism of `Pu'` is an isomorphism at `(Pt' W, Pt A)`. Then
`Pt` carries the projection morphism of `Pu` at `(W, A)` to an isomorphism. -/
theorem isIso_map_projectionMap_of_baseChange
    (hβ : ∀ W : DU, adju'.unit.app (Pt'.obj W) ≫ Pu'.map (β.app W) =
      Pt'.map (adju.unit.app W) ≫ σ.hom.app (Lu.obj W))
    (hsq : ∀ M N : DZ, Pt'.map (mu.hom.app (M, N)) ≫ mt'.hom.app (Pu.obj M, Pu.obj N) ≫
        TT'.map (σ.hom.app M ×ₘ σ.hom.app N) =
      σ.hom.app (TZ.obj (M, N)) ≫ Pu'.map (mt.hom.app (M, N)) ≫
        mu'.hom.app (Pt.obj M, Pt.obj N))
    (W : DU) (A : DZ) [IsIso (β.app W)] [IsIso (β.app (TU.obj (W, Pu.obj A)))]
    [IsIso (projectionMap Pu' TT TT' mu' adju' (Pt'.obj W) (Pt.obj A))] :
    IsIso (Pt.map (projectionMap Pu TZ TU mu adju W A)) := by
  have h := projectionMap_baseChange adju adju' Pt Pt' σ TZ TU TT TT' mu mu' mt mt' β hβ hsq W A
  have : IsIso (𝟙 (Pt'.obj W) ×ₘ σ.hom.app A) :=
    (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have : IsIso (β.app W ×ₘ 𝟙 (Pt.obj A)) := (isIso_prod_iff _ _).2 ⟨inferInstance, inferInstance⟩
  have : IsIso (β.app (TU.obj (W, Pu.obj A)) ≫ Pt.map (projectionMap Pu TZ TU mu adju W A) ≫
      mt.hom.app (Lu.obj W, A)) := by
    rw [h]; infer_instance
  have : IsIso (Pt.map (projectionMap Pu TZ TU mu adju W A) ≫ mt.hom.app (Lu.obj W, A)) :=
    IsIso.of_isIso_comp_left (β.app (TU.obj (W, Pu.obj A))) _
  exact IsIso.of_isIso_comp_right _ (mt.hom.app (Lu.obj W, A))

/-- The statement of `isIso_map_projectionMap_of_baseChange` for an isomorphism `σ` given by
isomorphisms of both composites with one functor. -/
theorem isIso_map_projectionMap_of_baseChange_of_tensorComparisonCompatible
    {Φ : DZ ⥤ DT'} (eg : Pu ⋙ Pt' ≅ Φ) (ef : Pt ⋙ Pu' ≅ Φ)
    (e : σ = DCAG.AffineProjectionFormula.squareCompositeIso eg ef)
    (hβ : IsMateOf adju adju' Pt Pt' σ β)
    (hsq : ∀ M N : DZ, DCAG.AffineProjectionFormula.TensorComparisonCompatible eg ef TZ TU TT TT'
      mt.hom mt'.hom mu.hom mu'.hom M N)
    (W : DU) (A : DZ) (hβW : IsIso (β.app W)) (hβT : IsIso (β.app (TU.obj (W, Pu.obj A))))
    (hπ : IsIso (projectionMap Pu' TT TT' mu' adju' (Pt'.obj W) (Pt.obj A))) :
    IsIso (Pt.map (projectionMap Pu TZ TU mu adju W A)) := by
  refine isIso_map_projectionMap_of_baseChange adju adju' Pt Pt' σ TZ TU TT TT' mu mu' mt mt' β
    (unit_comp_map_eq_of_eq_mate adju adju' Pt Pt' σ β hβ) (fun M N ↦ ?_) W A
  subst e
  exact hsq M N

end BaseChange

end DCAG.Cohomology.DerivedInternalHomPullback.Transpose

end
