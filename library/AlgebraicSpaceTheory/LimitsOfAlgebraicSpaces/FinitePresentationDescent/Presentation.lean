/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; split into modules; names.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.Relations
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition

/-!
# Étale presentations over a stage

An algebraic space `Y` of finite presentation over the limit of `D` has an affine étale atlas
`W ⟶ Y` such that `W` and its kernel pair `K`, with the projections `K ⟶ W`, are the base changes of
objects of finite presentation over a stage and of morphisms between them.

## Main results

* `AlgebraicGeometry.Space.exists_atlas_isPullback_stage`: the atlas and its kernel pair are base
  changes from a stage.
* `AlgebraicGeometry.Space.exists_model_of_isPairBaseChange`: if the presentation of `Y` comes from
  a stage, then so does `Y`.

## References

* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {I : Type u} [Category.{u} I]
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {i j : I}
  (hD : ∀ i, IsAlgebraicSpace B S hS (D.obj i))
  (hAffine : ∀ {i j : I} (f : i ⟶ j), IsAffineHom B S hS (D.map f))
  (hQc : ∀ i, IsQuasiCompactSpace B S hS (D.obj i))
  (hQs : ∀ i, IsAbsolutelyQuasiSeparated B S hS (D.obj i))
  (hconv : SiteContainsBaseChangeLimits B S hS D) (hDlim : IsAlgebraicSpace B S hS (limit D))

/-- An object over the limit that is the base change of one over a stage is the base change of its
base change to a later stage. -/
theorem exists_isPullback_limitπ {e : j ⟶ i} {V V' W : BigFppfOver B S hS}
    {v : yoneda.obj V ⟶ D.obj i} {a : W ⟶ V} {x : yoneda.obj W ⟶ limit D}
    (h : IsPullback (yoneda.map a) x v (limit.π D i)) {β : V' ⟶ V} {v' : yoneda.obj V' ⟶ D.obj j}
    (hV' : IsPullback (yoneda.map β) v' v (D.map e)) :
    ∃ a' : W ⟶ V', yoneda.map a' ≫ yoneda.map β = yoneda.map a ∧
      IsPullback (yoneda.map a') x v' (limit.π D j) := by
  have h' : IsPullback (yoneda.map a) x v (limit.π D j ≫ D.map e) := by rwa [limit.w]
  refine ⟨yoneda.preimage (hV'.lift (yoneda.map a) (x ≫ limit.π D j)
    (by rw [Category.assoc, h'.w])), ?_, ?_⟩
  · rw [yoneda.map_preimage, hV'.lift_fst]
  · rw [yoneda.map_preimage]
    exact h'.of_right' hV'

variable [IsCofiltered I] {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)

include hD hAffine hQc hQs hconv hDlim hY in
/-- An algebraic space of finite presentation over the limit has an affine étale atlas that is,
with its kernel pair, the base change of objects of finite presentation over a stage. -/
theorem exists_atlas_isPullback_stage {f : Y ⟶ limit D} (hf : IsFinitePresentation B S hS f) :
    ∃ (W K : BigFppfOver B S hS) (w : yoneda.obj W ⟶ Y) (k₁ k₂ : K ⟶ W),
      representableSurjective B S hS w ∧ representableEtale B S hS w ∧
      IsPullback (yoneda.map k₁) (yoneda.map k₂) w w ∧
      ∃ (l : I) (W₀ R₀ : BigFppfOver B S hS) (ω : yoneda.obj W₀ ⟶ D.obj l)
        (ρ : yoneda.obj R₀ ⟶ D.obj l) (a : W ⟶ W₀) (b : K ⟶ R₀),
        IsAffine ((BigFppfOver.toScheme B S hS).obj W₀) ∧ IsFinitePresentation B S hS ω ∧
        IsFinitePresentation B S hS ρ ∧ IsPullback (yoneda.map a) (w ≫ f) ω (limit.π D l) ∧
        IsPullback (yoneda.map b) (yoneda.map k₁ ≫ w ≫ f) ρ (limit.π D l) := by
  obtain ⟨i⟩ := IsCofiltered.nonempty (C := I)
  obtain ⟨U₀, p₀, hs₀, he₀⟩ := exists_affine_etale_atlas B S hS (hD i) (hQc i)
  obtain ⟨C, ⟨L⟩⟩ := AffineChartSystem.exists_limitBridge hAffine hconv U₀ p₀
  have hYqs := isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hY
    (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hDlim (hQs i)
      (isQuasiSeparated_of_isAffineHom B S hS (limit.π D i) hDlim (hD i)
        (isAffineHom_limitπ_of_siteContainsBaseChangeLimits B S hS D hconv hAffine i))) hf.2.2
  obtain ⟨W, w, g, hws, hwe, hw, hg⟩ := exists_affine_finitePresentation_chart B S hS hDlim hY f hf
    ⟨L.cone.pt, L.isAffine_pt⟩ L.toLimit (MorphismProperty.of_isPullback L.isPullback.flip hs₀)
    (MorphismProperty.of_isPullback L.isPullback.flip he₀)
  let K := atlasKernelPair B S hS w hY.diagonal_representable
  have hKg : AlgebraicGeometry.FinitePresentation
      ((BigFppfOver.toScheme B S hS).map (K.s ≫ g)) := by
    have hK := finitePresentation_atlasKernelPair_s B S hS hY hYqs W w hwe
    have := hK.1; have := hK.2.1; have := hK.2.2
    have := hg.1; have := hg.2.1; have := hg.2.2
    rw [Functor.map_comp]
    exact ⟨inferInstance, inferInstance, inferInstance⟩
  obtain ⟨j, W₀, ω, a, hω, hW₀, ha⟩ := C.exists_isPullback_stage L hD hQs he₀ W.obj g hg
  obtain ⟨k, R₀, ρ, b, hρ, -, hb⟩ := C.exists_isPullback_stage L hD hQs he₀ K.R (K.s ≫ g) hKg
  obtain ⟨W₁, β, ω₁, hβ, hω₁, hW₁⟩ := exists_site_isPullback B S hS (hD _) (hD _)
    (hAffine (IsCofiltered.minToLeft j.left k.left)) hω
  obtain ⟨R₁, γ, ρ₁, hγ, hρ₁, -⟩ := exists_site_isPullback B S hS (hD _) (hD _)
    (hAffine (IsCofiltered.minToRight j.left k.left)) hρ
  obtain ⟨a₁, -, ha₁⟩ := exists_isPullback_limitπ ha hβ
  obtain ⟨b₁, -, hb₁⟩ := exists_isPullback_limitπ hb hγ
  refine ⟨W.obj, K.R, w, K.s, K.t, hws, hwe, K.kernelPair, _, W₁, R₁, ω₁, ρ₁, a₁, b₁,
    hW₁ (hW₀ W.property), hω₁, hρ₁, hw ▸ ha₁, ?_⟩
  rw [← hw, ← Category.assoc, ← yoneda.map_comp]
  exact hb₁

include hD hAffine hQc hQs hconv hDlim in
/-- Let `W ⟶ L` and `K ⟶ L` be the base changes to the limit `L` of objects `W₀` and `R₀` of finite
presentation over a stage `D i`. A pair of morphisms `K ⟶ W` over `L` comes from a morphism to
`W₀ ×_{D i} W₀` from the base change of `R₀` to a later stage. -/
theorem exists_pullback_hom_of_isPullback {W K W₀ R₀ : BigFppfOver B S hS} {k₁ k₂ : K ⟶ W}
    {x : yoneda.obj W ⟶ limit D} (hk : yoneda.map k₁ ≫ x = yoneda.map k₂ ≫ x)
    {ω : yoneda.obj W₀ ⟶ D.obj i} {ρ : yoneda.obj R₀ ⟶ D.obj i} {a : W ⟶ W₀} {b : K ⟶ R₀}
    (hω : IsFinitePresentation B S hS ω) (hρ : IsFinitePresentation B S hS ρ)
    (ha : IsPullback (yoneda.map a) x ω (limit.π D i))
    (hb : IsPullback (yoneda.map b) (yoneda.map k₁ ≫ x) ρ (limit.π D i)) :
    ∃ (m : I) (e : m ⟶ i) (G : pullback ρ (D.map e) ⟶ pullback ω ω),
      G ≫ pullback.fst ω ω ≫ ω = pullback.fst ρ (D.map e) ≫ ρ ∧
      hb.isoPullback.hom ≫ pullbackToStage ρ e ≫ G ≫ pullback.fst ω ω = yoneda.map (k₁ ≫ a) ∧
      hb.isoPullback.hom ≫ pullbackToStage ρ e ≫ G ≫ pullback.snd ω ω = yoneda.map (k₂ ≫ a) := by
  have hW := isAlgebraicSpace_yoneda B S hS W₀
  have hR := isAlgebraicSpace_yoneda B S hS R₀
  have hWW := isAlgebraicSpace_pullback B S hS ω ω hW hW (hD i)
  have hka : yoneda.map (k₁ ≫ a) ≫ ω = yoneda.map (k₂ ≫ a) ≫ ω := by
    simp only [yoneda.map_comp, Category.assoc, ha.w, reassoc_of% hk]
  have hωω : IsFinitePresentation B S hS (pullback.fst ω ω ≫ ω) :=
    isFinitePresentation_comp B S hS hWW hW (hD i) _ ω (isFinitePresentation_of_isPullback B S hS
      hWW hW hW (hD i) (IsPullback.of_hasPullback ω ω).flip hω) hω
  obtain ⟨m, e, G, hG, hGl⟩ := exists_pullbackToStage_comp_eq hD hAffine hconv hQs hDlim hR
    (isQuasiCompactSpace_of_isFinitePresentation B S hS ρ (hD i) (hQc i) hρ)
    (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hR (hQs i) hρ.2.2)
    hWW ρ (pullback.fst ω ω ≫ ω) hωω.1
    (hb.isoPullback.inv ≫ pullback.lift (yoneda.map (k₁ ≫ a)) (yoneda.map (k₂ ≫ a)) hka) (by
      rw [← cancel_epi hb.isoPullback.hom]
      simp only [Category.assoc, Iso.hom_inv_id_assoc, pullback.lift_fst_assoc,
        IsPullback.isoPullback_hom_fst_assoc, hb.w, yoneda.map_comp, ha.w])
  exact ⟨m, e, G, hG, by rw [reassoc_of% hGl, Iso.hom_inv_id_assoc, pullback.lift_fst],
    by rw [reassoc_of% hGl, Iso.hom_inv_id_assoc, pullback.lift_snd]⟩

omit [IsCofiltered I] in
/-- Let the objects `W₁` and `R₁` over a stage `D m` be the base changes of `W₀` and `R₀`, and let
`G` be a morphism from `R₁` to `W₀ ×_{D i} W₀`. If `G` is `(k₁, k₂)` over the limit, the
pair of morphisms `R₁ ⟶ W₁` that it gives has the base change `(k₁, k₂)` to the limit. -/
theorem exists_isPairBaseChange_of_pullback_hom {W K W₀ R₀ W₁ R₁ : BigFppfOver B S hS}
    {k₁ k₂ : K ⟶ W} {x : yoneda.obj W ⟶ limit D}
    (hk : yoneda.map k₁ ≫ x = yoneda.map k₂ ≫ x) {ω : yoneda.obj W₀ ⟶ D.obj i}
    {ρ : yoneda.obj R₀ ⟶ D.obj i} {a : W ⟶ W₀} {b : K ⟶ R₀}
    (ha : IsPullback (yoneda.map a) x ω (limit.π D i))
    (hb : IsPullback (yoneda.map b) (yoneda.map k₁ ≫ x) ρ (limit.π D i)) {e : j ⟶ i}
    {G : pullback ρ (D.map e) ⟶ pullback ω ω}
    (hG : G ≫ pullback.fst ω ω ≫ ω = pullback.fst ρ (D.map e) ≫ ρ)
    (hG₁ : hb.isoPullback.hom ≫ pullbackToStage ρ e ≫ G ≫ pullback.fst ω ω = yoneda.map (k₁ ≫ a))
    (hG₂ : hb.isoPullback.hom ≫ pullbackToStage ρ e ≫ G ≫ pullback.snd ω ω = yoneda.map (k₂ ≫ a))
    {β : W₁ ⟶ W₀} {ω₁ : yoneda.obj W₁ ⟶ D.obj j} (hW₁ : IsPullback (yoneda.map β) ω₁ ω (D.map e))
    {γ : R₁ ⟶ R₀} {ρ₁ : yoneda.obj R₁ ⟶ D.obj j}
    (hR₁ : IsPullback (yoneda.map γ) ρ₁ ρ (D.map e)) :
    ∃ (s t : R₁ ⟶ W₁) (a₁ : W ⟶ W₁) (b₁ : K ⟶ R₁), yoneda.map s ≫ ω₁ = ρ₁ ∧
      yoneda.map t ≫ ω₁ = ρ₁ ∧ IsPairBaseChange s t ω₁ (limit.π D j) a₁ x b₁ k₁ k₂ := by
  let c := pullback.lift (yoneda.map γ) ρ₁ hR₁.w
  have hc : c ≫ pullback.fst ρ (D.map e) = yoneda.map γ := pullback.lift_fst _ _ _
  let s := yoneda.preimage (hW₁.lift (c ≫ G ≫ pullback.fst ω ω) ρ₁
    (by simp only [Category.assoc, hG, reassoc_of% hc, hR₁.w]))
  let t := yoneda.preimage (hW₁.lift (c ≫ G ≫ pullback.snd ω ω) ρ₁
    (by simp only [Category.assoc, ← pullback.condition, hG, reassoc_of% hc, hR₁.w]))
  have hs : yoneda.map s ≫ ω₁ = ρ₁ := by rw [yoneda.map_preimage, hW₁.lift_snd]
  have ht : yoneda.map t ≫ ω₁ = ρ₁ := by rw [yoneda.map_preimage, hW₁.lift_snd]
  have hsβ : yoneda.map s ≫ yoneda.map β = c ≫ G ≫ pullback.fst ω ω := by
    rw [yoneda.map_preimage, hW₁.lift_fst]
  have htβ : yoneda.map t ≫ yoneda.map β = c ≫ G ≫ pullback.snd ω ω := by
    rw [yoneda.map_preimage, hW₁.lift_fst]
  obtain ⟨a₁, haβ, ha₁⟩ := exists_isPullback_limitπ ha hW₁
  obtain ⟨b₁, hbγ, hb₁⟩ := exists_isPullback_limitπ hb hR₁
  have hbc : yoneda.map b₁ ≫ c = hb.isoPullback.hom ≫ pullbackToStage ρ e := by
    apply pullback.hom_ext
    · rw [Category.assoc, hc, hbγ, Category.assoc, pullbackToStage_fst,
        IsPullback.isoPullback_hom_fst]
    · rw [Category.assoc, pullback.lift_snd, hb₁.w, Category.assoc hb.isoPullback.hom,
        pullbackToStage_snd, IsPullback.isoPullback_hom_snd_assoc]
  refine ⟨s, t, a₁, b₁, hs, ht, ⟨ha₁, by rwa [hs], yoneda.map_injective (hW₁.hom_ext ?_ ?_),
    yoneda.map_injective (hW₁.hom_ext ?_ ?_), hk⟩⟩ <;>
    simp only [yoneda.map_comp, Category.assoc]
  · rw [haβ, hsβ, reassoc_of% hbc, hG₁, yoneda.map_comp]
  · rw [ha₁.w, hs, hb₁.w, Category.assoc]
  · rw [haβ, htβ, reassoc_of% hbc, hG₂, yoneda.map_comp]
  · rw [ha₁.w, ht, hb₁.w, hk, Category.assoc]

include hD hAffine hQc hQs hconv hDlim in
/-- Let `Y` be an algebraic space over the limit whose étale presentation is the base change of a
pair of morphisms `R₀ ⟶ W₀` between objects of finite presentation over a stage, with `W₀` affine.
Then `Y` is the base change of an algebraic space of finite presentation over a later stage. -/
theorem exists_model_of_isPairBaseChange (Y : Over (limit D)) (hY : IsAlgebraicSpace B S hS Y.left)
    {W K W₀ R₀ : BigFppfOver B S hS} {w : yoneda.obj W ⟶ Y.left} {k₁ k₂ : K ⟶ W}
    (hws : representableSurjective B S hS w) (hwe : representableEtale B S hS w)
    (hK : IsPullback (yoneda.map k₁) (yoneda.map k₂) w w)
    (hW₀ : IsAffine ((BigFppfOver.toScheme B S hS).obj W₀)) {ω : yoneda.obj W₀ ⟶ D.obj i}
    {s t : R₀ ⟶ W₀} (hω : IsFinitePresentation B S hS ω)
    (hρ : IsFinitePresentation B S hS (yoneda.map s ≫ ω))
    (hst : yoneda.map s ≫ ω = yoneda.map t ≫ ω) {a : W ⟶ W₀} {b : K ⟶ R₀}
    (h : IsPairBaseChange s t ω (limit.π D i) a (w ≫ Y.hom) b k₁ k₂) :
    ∃ (j : I) (Y' : Over (D.obj j)), IsAlgebraicSpace B S hS Y'.left ∧
      IsFinitePresentation B S hS Y'.hom ∧ Nonempty (Y ≅ (Over.pullback (limit.π D j)).obj Y') := by
  have hW := isAlgebraicSpace_yoneda B S hS W₀
  have hR := isAlgebraicSpace_yoneda B S hS R₀
  have hfp {r : R₀ ⟶ W₀} (hr : yoneda.map r ≫ ω = yoneda.map s ≫ ω) :
      AlgebraicGeometry.FinitePresentation ((BigFppfOver.toScheme B S hS).map r) :=
    finitePresentation_of_yoneda B S hS r (isFinitePresentation_of_comp_eq B S hS (hD i) (hQc i)
      (hQs i) hR hW hρ hω _ hr)
  obtain ⟨j₁, h₁⟩ := exists_isEquivalenceRelationAfter hD hAffine hQc hQs hconv hDlim hR hW hρ
    hω hst (isEquivalenceRelationAfter_of_kernelPair hst hK h.isPullback h.isPullback'
      (by rw [← yoneda.map_comp, ← yoneda.map_comp, h.comp_left])
      (by rw [← yoneda.map_comp, ← yoneda.map_comp, h.comp_right]))
  obtain ⟨j₂, h₂⟩ := AffineChartSystem.exists_forall_etale hAffine hconv (W₀ := ⟨W₀, hW₀⟩) ω s
    (hfp rfl) h.isPullback h.isPullback_left (hwe.property w (yoneda.map k₂) k₁ hK.flip)
  obtain ⟨j₃, h₃⟩ := AffineChartSystem.exists_forall_etale hAffine hconv (W₀ := ⟨W₀, hW₀⟩) ω t
    (hfp hst.symm) h.isPullback (h.isPullback_right hst) (hwe.property w (yoneda.map k₁) k₂ hK)
  obtain ⟨j, b₁, b₂, b₃, -, -⟩ := exists_common_stage j₁ j₂ j₃ j₃
  have h' : IsEquivalenceRelationAfter (yoneda.map s) (yoneda.map t) ω (D.map j.hom) := by
    rw [← Over.w b₁, D.map_comp]
    exact h₁.precomp _
  have h'' : IsPairBaseChange s t ω (limit.π D j.left ≫ D.map j.hom) a (w ≫ Y.hom) b k₁ k₂ := by
    rwa [limit.w]
  exact ⟨j.left, exists_overPullback_iso_of_isEquivalenceRelationAfter (hD i) (hD j.left)
    (hQc j.left) (hQs j.left) (hAffine j.hom) (limit.π D j.left) hDlim hW₀ hω hρ hst h'
    (fun x y hx _ _ hP ↦ h₂ x _ (comp_eq_comp_map_left b₂ hx) hP)
    (fun x y hx _ _ hP ↦ h₃ x _ (comp_eq_comp_map_left b₃ hx) hP) Y hY hws hwe hK h''⟩

end AlgebraicGeometry.Space
