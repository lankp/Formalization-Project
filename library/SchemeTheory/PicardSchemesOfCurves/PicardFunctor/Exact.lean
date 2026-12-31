/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardScheme/PicardSequenceSplitExact/SplittingExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; part of a file; names, texts,
proofs.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.PicardFunctor.Splitting
public import SchemeTheory.ConstructionsOfSchemes.PicardScheme.PicardSequenceSplitExact.DescentGluing

/-!
# Exactness of the Picard sequence in the middle

Let $f \colon X \to S$ be a morphism of a big fppf site with a section $\sigma$, and suppose that
$\mathcal{O}_T \to \pi_* \mathcal{O}_{X_T}$ is an isomorphism for all test schemes $T$, where
$\pi \colon X_T \to T$ is the projection. A Picard class of $X_T$ is zero in
$\operatorname{Pic}_{X/S}(T)$ if and only if it is the pullback of a Picard class of $T$.

## Main results

* `DCAG.PicardFunctor.baseChange_presieve_mem_fpqcPrecoverage`: the base change of a covering
  family of $T$ is an fpqc covering of $X_T$.
* `DCAG.PicardFunctor.eq_zero_of_schemePullbackClass_baseChangeSection_eq_zero`: a Picard class of
  $X_T$ is zero if its pullback along the section $\sigma_T$ is zero and it is zero on the base
  change of a covering family of $T$.
* `DCAG.PicardFunctor.exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom`: exactness.

## References

* [Stacks Project, Tag 0B9N](https://stacks.math.columbia.edu/tag/0B9N)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite DCAG.Picard
open CategoryTheory.Pseudofunctor.LocallyDiscreteOpToCat

universe u

namespace DCAG.PicardFunctor

variable (B : BigFppfSite.{u}) {X S : Scheme.{u}} (hX : B.Contains X) (hS : B.Contains S)
  (f : B.obj hX ⟶ B.obj hS)

/-- The base change to `X` of a covering family of a test scheme `T` is an fpqc covering of
`X_T`. -/
theorem baseChange_presieve_mem_fpqcPrecoverage (T : BigFppfOver B S hS)
    (E : PreZeroHypercover.{u + 1} T) (hE : BigFppfOver.IsCovering B S hS ⟨T, E⟩) :
    Presieve.ofArrows (fun i : E.I₀ ↦ baseChange B hX hS f (E.X i))
        (fun i : E.I₀ ↦ baseChangeMap B hX hS f (E.f i)) ∈
      Scheme.fpqcPrecoverage.{u} (baseChange B hX hS f T) := by
  have hfppf : Presieve.ofArrows (fun i : E.I₀ ↦ B.inclusion.obj (E.X i).left)
      (fun i : E.I₀ ↦ B.inclusion.map (E.f i).left) ∈
      Scheme.fppfPrecoverage (B.inclusion.obj T.left) := by
    simpa only [IsFppfCovering, Precoverage.mem_comap_iff, Presieve.map_ofArrows,
      PreZeroHypercover.map, Over.forget_obj, Over.forget_map] using hE.1
  exact Scheme.fppfPrecoverage_le_fpqcPrecoverage _ <|
    Precoverage.mem_coverings_of_isPullback _ hfppf (baseChangeProj B hX hS f T) _ _
      fun i ↦ baseChangeMap_isPullback_proj B hX hS f (E.f i)

/-! ### Homomorphisms with a given restriction along the sections -/

/-- The pullback of modules along `g`. -/
local notation "pb(" g ")" =>
  Functor.obj (Cat.Hom.toFunctor (modulePullbackPseudofunctor.map
    (Quiver.Hom.toLoc (Quiver.Hom.op g))))

/-- Let `s` be a section of a morphism `h : Y ⟶ V` with `𝒪_V = h_* 𝒪_Y`, and let `L` and `M` be
invertible modules on `Z` with isomorphic pullbacks along `p : Y ⟶ Z`. Every isomorphism between
their pullbacks along `s ≫ p` is the restriction of one between their pullbacks along `p`. -/
private theorem exists_iso_pullHom_hom_eq {Y Z V : Scheme.{u}} (p : Y ⟶ Z) (h : Y ⟶ V) (s : V ⟶ Y)
    (hs : s ≫ h = 𝟙 V) (hc : IsIso h.toLRSHom.toHom.c) (L M : Z.Modules)
    (hL : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 L)
    (hM : DCAG.SheafOfModules.IsInvertible Z.presheaf Z.ringCatSheaf.2 M)
    (e : pb(p) L ≅ pb(p) M) (γ : pb(s ≫ p) L ≅ pb(s ≫ p) M) :
    ∃ ψ : pb(p) L ≅ pb(p) M, pullHom ψ.hom s (s ≫ p) (s ≫ p) rfl rfl = γ.hom := by
  obtain ⟨a, ha⟩ := (bijective_pullHom_section' p p h s hs hc L M hL hM e _ _ rfl rfl).surjective
    γ.hom
  obtain ⟨b, hb⟩ := (bijective_pullHom_section' p p h s hs hc M L hM hL e.symm _ _ rfl
    rfl).surjective γ.inv
  dsimp only at ha hb
  refine ⟨⟨a, b,
    (bijective_pullHom_section' p p h s hs hc L L hL hL (Iso.refl _) _ _ rfl rfl).injective ?_,
    (bijective_pullHom_section' p p h s hs hc M M hM hM (Iso.refl _) _ _ rfl rfl).injective ?_⟩,
    ha⟩
  · rw [pullHom_comp' a b s _ _ _ rfl rfl rfl, ha, hb, γ.hom_inv_id]
    exact (pullHom_id' ..).symm
  · rw [pullHom_comp' b a s _ _ _ rfl rfl rfl, ha, hb, γ.inv_hom_id]
    exact (pullHom_id' ..).symm

variable (σ : S ⟶ X) (hσ : σ ≫ B.inclusion.map f = 𝟙 S)

/-- For morphisms `W ⟶ U ⟶ T` of test schemes `W ⟶ U ⟶ X_U ⟶ X_T` is `W ⟶ X_W ⟶ X_T`. -/
private theorem inclusion_map_comp_baseChangeSection_comp {T U W : BigFppfOver B S hS} (g : U ⟶ T)
    (b : W ⟶ U) (k : W ⟶ T) (hk : b ≫ g = k) :
    B.inclusion.map b.left ≫ baseChangeSection B hX hS f σ hσ U ≫ baseChangeMap B hX hS f g =
      baseChangeSection B hX hS f σ hσ W ≫ baseChangeMap B hX hS f k := by
  subst hk
  rw [← Category.assoc, ← baseChangeSection_comp_baseChangeMap B hX hS f σ hσ b,
    Category.assoc, baseChangeMap_comp]

/-- The restriction to `U` of a homomorphism between the pullbacks to `T` of two modules on `X_T`,
for a morphism `U ⟶ T` of test schemes. -/
private def sectionRestrict {T : BigFppfOver B S hS} {L M : (baseChange B hX hS f T).Modules}
    (β : pb(baseChangeSection B hX hS f σ hσ T) L ⟶ pb(baseChangeSection B hX hS f σ hσ T) M)
    {U : BigFppfOver B S hS} (g : U ⟶ T) :
    pb(baseChangeSection B hX hS f σ hσ U ≫ baseChangeMap B hX hS f g) L ⟶
      pb(baseChangeSection B hX hS f σ hσ U ≫ baseChangeMap B hX hS f g) M :=
  pullHom β (B.inclusion.map g.left) _ _
    (baseChangeSection_comp_baseChangeMap B hX hS f σ hσ g).symm
    (baseChangeSection_comp_baseChangeMap B hX hS f σ hσ g).symm

/-- Restricting to `U` and then to `W` is restricting to `W`. -/
private theorem pullHom_sectionRestrict {T : BigFppfOver B S hS}
    {L M : (baseChange B hX hS f T).Modules}
    (β : pb(baseChangeSection B hX hS f σ hσ T) L ⟶ pb(baseChangeSection B hX hS f σ hσ T) M)
    {U W : BigFppfOver B S hS} (g : U ⟶ T) (b : W ⟶ U) (k : W ⟶ T) (hk : b ≫ g = k) :
    pullHom (sectionRestrict B hX hS f σ hσ β g) (B.inclusion.map b.left) _ _
        (inclusion_map_comp_baseChangeSection_comp B hX hS f σ hσ g b k hk)
        (inclusion_map_comp_baseChangeSection_comp B hX hS f σ hσ g b k hk) =
      sectionRestrict B hX hS f σ hσ β k := by
  have hg : B.inclusion.map b.left ≫ B.inclusion.map g.left = B.inclusion.map k.left := by
    rw [← hk, Over.comp_left, Functor.map_comp]
  exact pullHom_pullHom_of_eq β (B.inclusion.map g.left) _ _ _ _
    (B.inclusion.map b.left) (B.inclusion.map k.left) hg _ _ _ _ _ _

/-- For morphisms `W ⟶ U ⟶ T` of test schemes: if a homomorphism over `X_U` restricts along the
section to the restriction of `β`, so does its pullback to `X_W`. -/
private theorem pullHom_pullHom_baseChangeMap {T : BigFppfOver B S hS}
    {L M : (baseChange B hX hS f T).Modules}
    (β : pb(baseChangeSection B hX hS f σ hσ T) L ⟶ pb(baseChangeSection B hX hS f σ hσ T) M)
    {U W : BigFppfOver B S hS} (g : U ⟶ T) (b : W ⟶ U) (k : W ⟶ T) (hk : b ≫ g = k)
    (hbg : baseChangeMap B hX hS f b ≫ baseChangeMap B hX hS f g = baseChangeMap B hX hS f k)
    (φ : pb(baseChangeMap B hX hS f g) L ⟶ pb(baseChangeMap B hX hS f g) M)
    (h : pullHom φ (baseChangeSection B hX hS f σ hσ U) _ _ rfl rfl =
      sectionRestrict B hX hS f σ hσ β g) :
    pullHom (pullHom φ (baseChangeMap B hX hS f b) _ _ hbg hbg)
        (baseChangeSection B hX hS f σ hσ W) _ _ rfl rfl =
      sectionRestrict B hX hS f σ hσ β k := by
  have hs := baseChangeSection_comp_baseChangeMap B hX hS f σ hσ b
  have p₂ := inclusion_map_comp_baseChangeSection_comp B hX hS f σ hσ g b k hk
  have p₁ := (Category.assoc _ _ _).trans p₂
  rw [pullHom_pullHom_of_eq φ (baseChangeMap B hX hS f b) _ _ hbg hbg
      (baseChangeSection B hX hS f σ hσ W) _ hs _ _ rfl rfl p₁ p₁,
    ← pullHom_pullHom_of_eq φ (baseChangeSection B hX hS f σ hσ U) _ _ rfl rfl
      (B.inclusion.map b.left) _ rfl _ _ p₂ p₂ p₁ p₁, h]
  exact pullHom_sectionRestrict B hX hS f σ hσ β g b k hk

/-! ### Gluing -/

variable (hO : ∀ U : BigFppfOver B S hS, IsIso (baseChangeProj B hX hS f U).toLRSHom.toHom.c)

include hO in
/-- For morphisms `U₁ ⟶ T` and `U₂ ⟶ T` of test schemes: two homomorphisms over `X_{U₁}` and
`X_{U₂}` that restrict along the sections to the restrictions of the same `β` have the same
pullback to `X_W` for every `W` over `U₁` and `U₂`. -/
private theorem pullHom_baseChangeMap_eq {T : BigFppfOver B S hS}
    {L M : (baseChange B hX hS f T).Modules}
    (hL : DCAG.SheafOfModules.IsInvertible (baseChange B hX hS f T).presheaf
      (baseChange B hX hS f T).ringCatSheaf.2 L)
    (hM : DCAG.SheafOfModules.IsInvertible (baseChange B hX hS f T).presheaf
      (baseChange B hX hS f T).ringCatSheaf.2 M)
    (β : pb(baseChangeSection B hX hS f σ hσ T) L ⟶ pb(baseChangeSection B hX hS f σ hσ T) M)
    {U₁ U₂ W : BigFppfOver B S hS} (g₁ : U₁ ⟶ T) (g₂ : U₂ ⟶ T) (b₁ : W ⟶ U₁) (b₂ : W ⟶ U₂)
    (k : W ⟶ T) (h₁ : b₁ ≫ g₁ = k) (h₂ : b₂ ≫ g₂ = k)
    (hb₁ : baseChangeMap B hX hS f b₁ ≫ baseChangeMap B hX hS f g₁ = baseChangeMap B hX hS f k)
    (hb₂ : baseChangeMap B hX hS f b₂ ≫ baseChangeMap B hX hS f g₂ = baseChangeMap B hX hS f k)
    (φ₁ : pb(baseChangeMap B hX hS f g₁) L ⟶ pb(baseChangeMap B hX hS f g₁) M)
    (φ₂ : pb(baseChangeMap B hX hS f g₂) L ⟶ pb(baseChangeMap B hX hS f g₂) M)
    (hφ₁ : pullHom φ₁ (baseChangeSection B hX hS f σ hσ U₁) _ _ rfl rfl =
      sectionRestrict B hX hS f σ hσ β g₁)
    (hφ₂ : pullHom φ₂ (baseChangeSection B hX hS f σ hσ U₂) _ _ rfl rfl =
      sectionRestrict B hX hS f σ hσ β g₂)
    (e : pb(baseChangeMap B hX hS f k) L ≅ pb(baseChangeMap B hX hS f k) M) :
    pullHom φ₁ (baseChangeMap B hX hS f b₁) _ _ hb₁ hb₁ =
      pullHom φ₂ (baseChangeMap B hX hS f b₂) _ _ hb₂ hb₂ := by
  refine (bijective_pullHom_section' (baseChangeMap B hX hS f k) (baseChangeMap B hX hS f k)
    (baseChangeProj B hX hS f W) (baseChangeSection B hX hS f σ hσ W)
    (baseChangeSection_comp_snd B hX hS f σ hσ W) (hO W) L M hL hM e _ _ rfl rfl).injective ?_
  exact (pullHom_pullHom_baseChangeMap B hX hS f σ hσ β g₁ b₁ k h₁ hb₁ φ₁ hφ₁).trans
    (pullHom_pullHom_baseChangeMap B hX hS f σ hσ β g₂ b₂ k h₂ hb₂ φ₂ hφ₂).symm

include hO in
/-- Homomorphisms over the base changes to the members `U i` of a family over `T` that restrict
along the sections to the restrictions of the same `β` agree on every scheme over two of them. -/
private theorem pullHom_eq_of_pullHom_section_eq {T : BigFppfOver B S hS}
    {L M : (baseChange B hX hS f T).Modules}
    (hL : DCAG.SheafOfModules.IsInvertible (baseChange B hX hS f T).presheaf
      (baseChange B hX hS f T).ringCatSheaf.2 L)
    (hM : DCAG.SheafOfModules.IsInvertible (baseChange B hX hS f T).presheaf
      (baseChange B hX hS f T).ringCatSheaf.2 M)
    (β : pb(baseChangeSection B hX hS f σ hσ T) L ⟶ pb(baseChangeSection B hX hS f σ hσ T) M)
    {ι : Type*} {U : ι → BigFppfOver B S hS} (g : ∀ i, U i ⟶ T)
    (ψ : ∀ i, pb(baseChangeMap B hX hS f (g i)) L ⟶ pb(baseChangeMap B hX hS f (g i)) M)
    (hψ : ∀ i, pullHom (ψ i) (baseChangeSection B hX hS f σ hσ (U i)) _ _ rfl rfl =
      sectionRestrict B hX hS f σ hσ β (g i))
    (e : ∀ (V : BigFppfOver B S hS) (i : ι) (b : V ⟶ U i),
      Nonempty (pb(baseChangeMap B hX hS f (b ≫ g i)) L ≅
        pb(baseChangeMap B hX hS f (b ≫ g i)) M))
    ⦃Y : Scheme.{u}⦄ (q : Y ⟶ baseChange B hX hS f T) ⦃i j : ι⦄
    (a : Y ⟶ baseChange B hX hS f (U i)) (b : Y ⟶ baseChange B hX hS f (U j))
    (ha : a ≫ baseChangeMap B hX hS f (g i) = q) (hb : b ≫ baseChangeMap B hX hS f (g j) = q) :
    pullHom (ψ i) a q q ha ha = pullHom (ψ j) b q q hb hb := by
  let c := bigFppfOverChosenPullback B hS (g i) (g j)
  have hc := isPullback_baseChangeMap_bigFppfOverChosenPullback B hX hS f (g i) (g j)
  have h₁ : baseChangeMap B hX hS f c.p₁ ≫ baseChangeMap B hX hS f (g i) =
      baseChangeMap B hX hS f (c.p₁ ≫ g i) := (baseChangeMap_comp B hX hS f _ _).symm
  have h₂ : baseChangeMap B hX hS f c.p₂ ≫ baseChangeMap B hX hS f (g j) =
      baseChangeMap B hX hS f (c.p₁ ≫ g i) := hc.w.symm.trans h₁
  have hq : hc.lift a b (ha.trans hb.symm) ≫ baseChangeMap B hX hS f (c.p₁ ≫ g i) = q := by
    rw [← h₁, ← Category.assoc, hc.lift_fst, ha]
  rw [← pullHom_pullHom_of_eq (ψ i) (baseChangeMap B hX hS f c.p₁) _ _ h₁ h₁
      (hc.lift a b (ha.trans hb.symm)) a (hc.lift_fst _ _ _) q q hq hq ha ha,
    ← pullHom_pullHom_of_eq (ψ j) (baseChangeMap B hX hS f c.p₂) _ _ h₂ h₂
      (hc.lift a b (ha.trans hb.symm)) b (hc.lift_snd _ _ _) q q hq hq hb hb,
    pullHom_baseChangeMap_eq B hX hS f σ hσ hO hL hM β (g i) (g j) c.p₁ c.p₂ _ rfl
      c.condition.symm h₁ h₂ (ψ i) (ψ j) (hψ i) (hψ j) (e _ i c.p₁).some]

/-! ### Exactness -/

include hσ hO in
/-- **A Picard class of `X_T` is zero if its pullback along the section `σ_T` is zero and it is
zero on the base change of a covering family of `T`.** -/
theorem eq_zero_of_schemePullbackClass_baseChangeSection_eq_zero (T : BigFppfOver B S hS)
    (E : PreZeroHypercover.{u + 1} T) (hE : BigFppfOver.IsCovering B S hS ⟨T, E⟩)
    (c : picardAt B hX hS f T)
    (hc : schemePullbackClass (baseChangeSection B hX hS f σ hσ T) c = 0)
    (hloc : ∀ i, picardMap B hX hS f (E.f i) c = 0) : c = 0 := by
  have hL := (picardRepresentative (baseChange B hX hS f T).toRingedSpace c).property
  have hO₁ := DCAG.SheafOfModules.isInvertible_unit (baseChange B hX hS f T).presheaf
    (baseChange B hX hS f T).ringCatSheaf.2
  obtain ⟨β⟩ := nonempty_pullHomIso_of_schemePullbackClass_eq_zero
    (baseChangeSection B hX hS f σ hσ T) c hc
  have e (V : BigFppfOver B S hS) (i : E.I₀) (b : V ⟶ E.X i) :=
    nonempty_pullHomIso_of_schemePullbackClass_eq_zero (baseChangeMap B hX hS f (b ≫ E.f i)) c <|
      (picardMap_comp B hX hS f b (E.f i) c).trans <|
        (congrArg (picardMapHom B hX hS f b) (hloc i)).trans (map_zero _)
  choose ψ hψ using fun i ↦ exists_iso_pullHom_hom_eq (baseChangeMap B hX hS f (E.f i))
    (baseChangeProj B hX hS f (E.X i)) (baseChangeSection B hX hS f σ hσ (E.X i))
    (baseChangeSection_comp_snd B hX hS f σ hσ (E.X i)) (hO _) _ _ hL hO₁
    (nonempty_pullHomIso_of_schemePullbackClass_eq_zero _ c (hloc i)).some
    ⟨sectionRestrict B hX hS f σ hσ β.hom (E.f i), sectionRestrict B hX hS f σ hσ β.inv (E.f i),
      pullHom_hom_comp_pullHom_inv β _ _ _ _ _, pullHom_inv_comp_pullHom_hom β _ _ _ _ _⟩
  have hcov := baseChange_presieve_mem_fpqcPrecoverage B hX hS f T E hE
  have hLq := isQuasicoherent_of_isInvertible _ hL
  have hOq := isQuasicoherent_of_isInvertible _ hO₁
  exact (eq_zero_iff_nonempty_iso_unit c).2 <|
    nonempty_iso_of_pullHom_hom_eq (fun i ↦ baseChangeMap B hX hS f (E.f i))
      (bijective_toDescentData_map_of_fpqc _ hcov _ _ hLq hOq)
      (bijective_toDescentData_map_of_fpqc _ hcov _ _ hOq hLq)
      (bijective_toDescentData_map_of_fpqc _ hcov _ _ hLq hLq)
      (bijective_toDescentData_map_of_fpqc _ hcov _ _ hOq hOq) ψ
      (pullHom_eq_of_pullHom_section_eq B hX hS f σ hσ hO hL hO₁ β.hom E.f
        (fun i ↦ (ψ i).hom) hψ e)

include σ hσ hO in
/-- **The sequence `0 → Pic(T) → Pic(X_T) → Pic_{X/S}(T) → 0` is exact at `Pic(X_T)`**: a Picard
class of `X_T` is zero in `Pic_{X/S}(T)` if and only if it is the pullback of a Picard class
of `T`. -/
@[stacks 0B9N "exactness in the middle"]
theorem exact_schemePullbackClass_baseChangeProj_toPicardFunctorHom (T : BigFppfOver B S hS) :
    Function.Exact (schemePullbackClass (baseChangeProj B hX hS f T))
      (toPicardFunctorHom B hX hS f T) := by
  intro c
  refine ⟨fun hc ↦ ⟨schemePullbackClass (baseChangeSection B hX hS f σ hσ T) c, ?_⟩, ?_⟩
  · obtain ⟨E, hE, hloc⟩ := exists_isCovering_picardMap_eq_zero B hX hS f T
      (normalizedClass B hX hS f σ hσ T c)
      ((toPicardFunctorHom_normalizedClass B hX hS f σ hσ T c).trans hc)
    exact (sub_eq_zero.1 (eq_zero_of_schemePullbackClass_baseChangeSection_eq_zero B hX hS f σ hσ
      hO T E hE _ (schemePullbackClass_baseChangeSection_normalizedClass B hX hS f σ hσ T c)
      hloc)).symm
  · rintro ⟨N, rfl⟩
    exact toPicardFunctorHom_schemePullbackClass_baseChangeProj B hX hS f T N

end DCAG.PicardFunctor

end
