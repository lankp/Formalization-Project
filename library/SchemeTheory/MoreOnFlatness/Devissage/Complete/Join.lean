/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/Join.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.Devissage
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.BaseChangeAt
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.ShrinkingSource
public import SchemeTheory.MoreOnFlatness.Devissage.EtaleNeighborhoodComplete

/-!
# A complete dévissage from a one-step dévissage and one of the cokernel

Let a one-step dévissage of $F/X/S$ at $x$ with smooth scheme $Y$ and a map $α$ from a free module
that is an isomorphism at the generic point of the distinguished fibre be given. If the cokernel of
$α$ is the restriction of a module on a scheme $X_1 ⊇ Y$ over $S$ that has a complete dévissage at
the distinguished point of $Y$, then $F$ has a complete dévissage at $x$ after elementary étale
neighbourhoods.

## Main results

* `AlgebraicGeometry.exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage`

## References

* [Stacks Project, Tag 05HR](https://stacks.math.columbia.edu/tag/05HR)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- A module isomorphic to the restriction of a quasi-coherent module of finite type is
quasi-coherent of finite type. -/
private lemma isQuasicoherent_and_isFiniteType_of_pullback_iso {X Y : Scheme.{u}} (j : Y ⟶ X)
    [IsOpenImmersion j] (M : X.Modules) (hq : M.IsQuasicoherent) (hf : M.IsFiniteType)
    {N : Y.Modules}
    (e : (Scheme.Modules.pullback j).obj M ≅ N) : N.IsQuasicoherent ∧ N.IsFiniteType :=
  ⟨SheafOfModules.isQuasicoherent_of_iso e (DCAG.Modules.isQuasicoherent_pullback j M hq),
    SheafOfModules.isFiniteType_of_iso e
      (SheafOfModules.pullback_isFiniteType j.toLRSHom.toShHom M)⟩

/-- A chain with distinguished points over `s` as one over an equal point `t`. -/
private def chainCongrPoint {S : Scheme.{u}} {s t : S} (h : s = t) {X : Scheme.{u}}
    {f : X ⟶ S} {F : X.Modules} {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent}
    {ht : F.IsFiniteType} {x : X} (C : DevissageChain s X f F hl hq ht)
    (P : PointedDevissageChain s X f F hl hq ht x C) :
    Σ' C' : DevissageChain t X f F hl hq ht,
      PointedDevissageChain t X f F hl hq ht x C' := by
  subst h
  exact ⟨C, P⟩

/-- Let a stage with distinguished points of `F` at `x` be given whose smooth scheme is a base
change of the source of a nonempty complete dévissage of a module with the cokernel of the stage as
its inverse image. Then `F` has a nonempty complete dévissage at `x`. -/
private theorem exists_nonemptyCompleteDevissageAt_of_stage {X S : Scheme.{u}} (f : X ⟶ S)
    (F : X.Modules) [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] (x : X)
    [IsAffine S] {s : S} (hfx : f x = s) (D' : DevissageStage f F s)
    (P' : PointedDevissageStage f F s x D') (hqC : D'.coker.IsQuasicoherent)
    (htC : D'.coker.IsFiniteType) (hlY : LocallyOfFiniteType D'.oneStep.g)
    {X₁ S₁ : Scheme.{u}} {f₁ : X₁ ⟶ S₁} {F₁ : X₁.Modules} (hl₁ : LocallyOfFiniteType f₁)
    (hq₁ : F₁.IsQuasicoherent) (ht₁ : F₁.IsFiniteType) {x₁ : X₁}
    (CD : @NonemptyCompleteDevissageAt X₁ S₁ f₁ F₁ x₁ hl₁ hq₁ ht₁) (h : S ⟶ S₁)
    (hres : IsIso (h.residueFieldMap (D'.oneStep.g P'.y))) (pX : D'.oneStep.Y ⟶ X₁)
    (hsq : IsPullback pX D'.oneStep.g f₁ h) (hx : pX P'.y = x₁)
    (eF : (Scheme.Modules.pullback pX).obj F₁ ≅ D'.coker) :
    Nonempty (NonemptyCompleteDevissageAt f F x) := by
  subst hfx
  have hs : h (D'.oneStep.g P'.y) = f₁ x₁ :=
    (Scheme.apply_eq_of_comp_eq hsq.w _).symm.trans (congrArg f₁ hx)
  have := hl₁
  have := hq₁
  have := ht₁
  have := hqC
  have := htC
  have := hlY
  obtain ⟨CH, hbc⟩ := exists_completeDevissage_baseChange (h := h)
    (s' := D'.oneStep.g P'.y) hs CD.toNonemptyCompleteDevissage pX hsq eF
  obtain ⟨DAt, -, -⟩ := exists_completeDevissageAt_baseChange (h := h) (x' := P'.y) hs hres
    CD pX hsq eF hx CH hbc
  obtain ⟨tail, tailP⟩ :=
    chainCongrPoint (P'.g_y rfl) DAt.toNonemptyCompleteDevissage.chain DAt.pointed
  exact ⟨⟨⟨DevissageChain.more D' hqC htC hlY tail⟩,
    PointedDevissageChain.more x D' hqC htC hlY tail P' tailP⟩⟩

/-- Let `W` be a principal open of the smooth scheme of a one-step dévissage at `x` and let `S₀` be
a principal open of `S`, containing the distinguished points. Then there are four opens for a
shrinking over some affine `S' ⊆ S₀` with the open `W ⊓ g ⁻¹ᵁ S'` of the smooth scheme. -/
private lemma exists_shrinkingOpens_smooth_le {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
    {x : X} [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : OneStepDevissageAt f F x) {W : D.toOneStepDevissage.Y.Opens}
    {a : Γ(D.toOneStepDevissage.Y, ⊤)} (hW : W = D.toOneStepDevissage.Y.basicOpen a) (hy : D.y ∈ W)
    {S₀ : S.Opens} {b : Γ(S, ⊤)} (hS₀ : S₀ = S.basicOpen b) (hs : f x ∈ S₀) :
    ∃ (S' : S.Opens) (X' : X.Opens) (A : D.toOneStepDevissage.ShrinkingOpens x D.y S' X'),
      A.Y' = W ⊓ D.toOneStepDevissage.g ⁻¹ᵁ S' ∧ S' ≤ S₀ ∧ IsAffine S'.toScheme := by
  obtain ⟨S₂, X₂, A, hA⟩ := exists_shrinkingOpens_smooth f F x D W a hW hy
  have := D.toOneStepDevissage.affine_S
  have hS : S₂ ⊓ S₀ = S.basicOpen (A.base_section * b) := by
    rw [Scheme.basicOpen_mul, ← A.base_standard, ← hS₀]
  refine ⟨S₂ ⊓ S₀, X₂ ⊓ f ⁻¹ᵁ (S₂ ⊓ S₀), A.restrict (S₂ ⊓ S₀) _ hS inf_le_left ⟨A.mem_base, hs⟩
    D.g_y,
    ?_, inf_le_right, hS ▸ inferInstance⟩
  change A.Y' ⊓ D.toOneStepDevissage.g ⁻¹ᵁ (S₂ ⊓ S₀) = _
  rw [hA, inf_assoc, inf_eq_right.mpr (D.toOneStepDevissage.g.preimage_mono inf_le_left)]

/-- Let `X' ⊆ X` lie over `S' ⊆ S`, let `V ⊆ S'` and let `j : Y ⟶ X` be an open immersion over `S`
with the part of `X'` over `V` as its image. Then `Y` is the base change of `X'` to `V`. -/
private lemma exists_isPullback_of_opensRange_eq {X S Y : Scheme.{u}} {f : X ⟶ S} {X' : X.Opens}
    {S' V : S.Opens} (hXS : X' ≤ f ⁻¹ᵁ S') (hV : V ≤ S') {r : X'.toScheme ⟶ S'.toScheme}
    (hr : r = f.resLE S' X' hXS) {j : Y ⟶ X} [IsOpenImmersion j] {g : Y ⟶ V.toScheme}
    (hj : j.opensRange = X' ⊓ f ⁻¹ᵁ V) (hg : j ≫ f = g ≫ V.ι) :
    ∃ p : Y ⟶ X'.toScheme, p ≫ X'.ι = j ∧ IsPullback p g r (S.homOfLE hV) := by
  subst hr
  have hsub : Set.range j ⊆ Set.range X'.ι := by
    rintro _ ⟨y, rfl⟩
    exact ⟨⟨j y, (hj.le ⟨y, rfl⟩ : _ ∈ X' ⊓ _).1⟩, rfl⟩
  let p := IsOpenImmersion.lift X'.ι j hsub
  have hp : p ≫ X'.ι = j := IsOpenImmersion.lift_fac _ _ _
  have hc : p ≫ f.resLE S' X' hXS = g ≫ S.homOfLE hV := by
    rw [← cancel_mono S'.ι, Category.assoc, Category.assoc, Scheme.Hom.resLE_comp_ι,
      Scheme.homOfLE_ι, ← Category.assoc, hp, hg]
  have hrange : X'.ι ''ᵁ p.opensRange = j.opensRange := by
    rw [← Scheme.Hom.opensRange_comp]
    simp only [hp]
  refine ⟨p, hp, (IsOpenImmersion.isPullback g p (S.homOfLE hV) _ hc
    (X'.ι.image_injective ?_)).flip⟩
  dsimp only
  rw [hrange, hj, Scheme.opensRange_homOfLE, ← Scheme.Hom.comp_preimage, Scheme.Hom.resLE_comp_ι,
    Scheme.Hom.comp_preimage, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι]

/-- If the restriction of `F` to an open neighbourhood of `x` has a complete dévissage at `x` over
an open neighbourhood of `f x`, then `F` has one after elementary étale neighbourhoods. -/
private lemma exists_etaleNeighborhood_completeDevissageAt_of_restrict {X S : Scheme.{u}}
    {f : X ⟶ S} {F : X.Modules} {x : X} [F.IsQuasicoherent] [F.IsFiniteType] {S' : S.Opens}
    {X' : X.Opens} (hXS : X' ≤ f ⁻¹ᵁ S') (hx : x ∈ X') (hs : f x ∈ S')
    (hl : LocallyOfFiniteType (f.resLE S' X' hXS)) [(F.restrict X'.ι).IsFiniteType]
    (D : CompleteDevissageAt (f.resLE S' X' hXS) (F.restrict X'.ι) ⟨x, hx⟩) :
    ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧ (h U.point = V.point) ∧
        ∃ (hft : LocallyOfFiniteType h)
          (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
          (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
          Nonempty (@CompleteDevissageAt _ _ h ((Scheme.Modules.pullback U.toBase).obj F)
            U.point hft hq hf) := by
  obtain ⟨hq, hf⟩ := isQuasicoherent_and_isFiniteType_of_pullback_iso X'.ι F inferInstance
    inferInstance
    (Iso.refl _)
  have d : CompleteDevissageAt (f.resLE S' X' hXS) ((Scheme.Modules.pullback X'.ι).obj F)
      (⟨x, hx⟩ : X'.toScheme) :=
    D.ofModuleIso ((Scheme.Modules.restrictFunctorIsoPullback X'.ι).app F).symm
  exact ⟨.ofEtale X'.ι ⟨x, hx⟩, .ofEtale S'.ι ⟨f x, hs⟩, f.resLE S' X' hXS,
    EtaleNeighborhood.isElementary_ofEtale_of_isOpenImmersion _ _,
    EtaleNeighborhood.isElementary_ofEtale_of_isOpenImmersion _ _,
    (Scheme.Hom.resLE_comp_ι f hXS).symm, Subtype.ext (Scheme.Hom.coe_resLE_apply f hXS ⟨x, hx⟩),
    hl, hq, hf, ⟨d⟩⟩

/-- Let `p` be a morphism to an open `O` that is `k ≫ j` as a morphism to the whole scheme. The
inverse image under `p` of the restriction of `F` to `O` is the inverse image under `k` of that
under `j`. -/
private def pullbackRestrictIsoOfComp {Y' Y X : Scheme.{u}} {k : Y' ⟶ Y} {j : Y ⟶ X} {O : X.Opens}
    {p : Y' ⟶ O.toScheme} (hp : p ≫ O.ι = k ≫ j) {F : X.Modules} {C : Y.Modules} {C' : Y'.Modules}
    (e : (Scheme.Modules.pullback j).obj F ≅ C) (e' : (Scheme.Modules.pullback k).obj C ≅ C') :
    (Scheme.Modules.pullback p).obj (F.restrict O.ι) ≅ C' :=
  (Scheme.Modules.pullback p).mapIso ((Scheme.Modules.restrictFunctorIsoPullback O.ι).app F) ≪≫
    (Scheme.Modules.pullbackComp p O.ι ≪≫ Scheme.Modules.pullbackCongr hp ≪≫
      (Scheme.Modules.pullbackComp k j).symm).app F ≪≫ (Scheme.Modules.pullback k).mapIso e ≪≫ e'

variable {X S X₁ : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X} [LocallyOfFiniteType f]
  [F.IsQuasicoherent] [F.IsFiniteType] (D : OneStepDevissageAt f F x) {r : ℕ}
  {α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
    (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G}
  (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
    (D.toOneStepDevissage.g.fiberι (f x) D.toOneStepDevissage.fiberGenericPoint))).map α))

include hα

/-- Let `α` be a map from a free module to the direct image of the module of a one-step dévissage at
`x` that is an isomorphism at the generic point of the distinguished fibre. Four opens for a
shrinking define a stage of the restriction of `F` whose smooth scheme is the given open of the
smooth scheme and whose cokernel is the restriction of the cokernel of `α`. -/
private lemma exists_stage_of_shrinkingOpens {S' : S.Opens} {X' : X.Opens}
    (A : D.toOneStepDevissage.ShrinkingOpens x D.y S' X') [(F.restrict X'.ι).IsFiniteType] :
    ∃ (D' : DevissageStage (f.resLE S' X' A.source_over_base) (F.restrict X'.ι) ⟨f x, A.mem_base⟩)
      (P' : PointedDevissageStage (f.resLE S' X' A.source_over_base) (F.restrict X'.ι)
        ⟨f x, A.mem_base⟩ ⟨x, A.mem_source⟩ D')
      (k : D'.oneStep.Y ⟶ D.toOneStepDevissage.Y) (_ : IsOpenImmersion k), k P'.y = D.y ∧
        k.opensRange = A.Y' ∧ k ≫ D.toOneStepDevissage.g = D'.oneStep.g ≫ S'.ι ∧
        Nonempty ((Scheme.Modules.pullback k).obj (cokernel α) ≅ D'.coker) := by
  obtain ⟨D', P', R, hP, hcart, hY, hjR, -, -⟩ :=
    exists_stageIsStandardRestriction_of_shrinkingOpens _ (.ofOneStepDevissageAt D r α hα) A
      (F.restrict X'.ι) (Iso.refl _)
  let k : D'.oneStep.Y ⟶ D.toOneStepDevissage.Y := R.jY
  have : IsOpenImmersion k := R.openImmersion_jY
  exact ⟨D', P', k, this, hP.y_eq, opensRange_eq_of_heq_ι A.Y' k hY hjR, R.smooth_comm,
    ⟨cokernelIsoOfStageIsStandardRestriction R hcart⟩⟩

/-- In the same situation, if the cokernel of `α` is zero, then `F` has a complete dévissage at `x`.
-/
private lemma exists_etaleNeighborhood_completeDevissageAt_of_isZero (hz : IsZero (cokernel α)) :
    ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧ (h U.point = V.point) ∧
        ∃ (hft : LocallyOfFiniteType h)
          (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
          (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
          Nonempty (@CompleteDevissageAt _ _ h ((Scheme.Modules.pullback U.toBase).obj F)
            U.point hft hq hf) := by
  obtain ⟨hqI, hfI⟩ := isQuasicoherent_and_isFiniteType_of_pullback_iso (𝟙 X) F inferInstance
    inferInstance (Iso.refl _)
  have d : CompleteDevissageAt f ((Scheme.Modules.pullback (𝟙 X)).obj F) x :=
    (CompleteDevissageAt.nonempty (.ofOneStepDevissageAt D r α hα hz)).ofModuleIso
      ((Scheme.Modules.pullbackId X).app F)
  exact ⟨.self X x, .self S (f x), f, EtaleNeighborhood.isElementary_self X x,
    EtaleNeighborhood.isElementary_self S (f x),
    (Category.id_comp f).trans (Category.comp_id f).symm, rfl, ‹_›, hqI, hfI, ⟨d⟩⟩

/-- In the same situation let `Y ⟶ X₁` be an open immersion over `S` of the smooth scheme `Y` and
let `F₁` be a module on `X₁` with the cokernel of `α` as its restriction to `Y`. If `F₁` has a
nonempty complete dévissage at the distinguished point of `Y`, then `F` has a complete dévissage at
`x` after elementary étale neighbourhoods. -/
private lemma exists_etaleNeighborhood_completeDevissageAt_of_nonemptyCompleteDevissageAt
    {f₁ : X₁ ⟶ S} {F₁ : X₁.Modules} [LocallyOfFiniteType f₁] [F₁.IsQuasicoherent]
    [F₁.IsFiniteType] {jY : D.toOneStepDevissage.Y ⟶ X₁} [IsOpenImmersion jY]
    (hjf : jY ≫ f₁ = D.toOneStepDevissage.g)
    (eC : (Scheme.Modules.pullback jY).obj F₁ ≅ cokernel α)
    (CD : NonemptyCompleteDevissageAt f₁ F₁ (jY D.y)) :
    ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧ (h U.point = V.point) ∧
        ∃ (hft : LocallyOfFiniteType h)
          (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
          (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
          Nonempty (@CompleteDevissageAt _ _ h ((Scheme.Modules.pullback U.toBase).obj F)
            U.point hft hq hf) := by
  obtain ⟨E, hE⟩ := CD.exists_standardShrinking_source f₁ F₁ (jY D.y) jY.opensRange ⟨D.y, rfl⟩
  have hy : f₁ (jY D.y) = f x := (Scheme.Hom.comp_apply _ _ _).symm.trans (hjf ▸ D.g_y)
  obtain ⟨S', X', A, hA, hS', hS'aff⟩ := exists_shrinkingOpens_smooth_le D (W := jY ⁻¹ᵁ E.X')
    (by rw [E.source_standard, Scheme.preimage_basicOpen_top]) E.mem_source E.base_standard
    (hy.subst (motive := (· ∈ E.S')) E.mem_base)
  have hF : (F.restrict X'.ι).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict _ F
  obtain ⟨D', P', k, _, hky, hk, hkg, ⟨eD⟩⟩ := exists_stage_of_shrinkingOpens D hα A
  have hrange : (k ≫ jY).opensRange = E.X' ⊓ f₁ ⁻¹ᵁ S' := by
    rw [Scheme.Hom.opensRange_comp, hk, hA, ← hjf, Scheme.Hom.comp_preimage,
      ← Scheme.Hom.preimage_inf, Scheme.Hom.image_preimage_eq_opensRange_inf,
      inf_eq_right.mpr (inf_le_left.trans hE)]
  obtain ⟨p, hp, hsq⟩ := exists_isPullback_of_opensRange_eq E.source_over_base hS'
    E.restricted_morphism_eq hrange
    ((Category.assoc _ _ _).trans ((congrArg (k ≫ ·) hjf).trans hkg))
  have : IsOpenImmersion p := MorphismProperty.of_isPullback hsq.flip inferInstance
  let eF := pullbackRestrictIsoOfComp hp eC eD
  obtain ⟨hqC, htC⟩ := isQuasicoherent_and_isFiniteType_of_pullback_iso p (F₁.restrict E.X'.ι)
    E.quasi_coherent E.finite_type eF
  have hpy : p P'.y = (⟨jY D.y, E.mem_source⟩ : E.X'.toScheme) := E.X'.ι.isOpenEmbedding.injective
    ((Scheme.apply_eq_of_comp_eq hp _).trans (congrArg jY hky))
  have hl : LocallyOfFiniteType (f.resLE S' X' A.source_over_base) := inferInstance
  obtain ⟨DJ⟩ := exists_nonemptyCompleteDevissageAt_of_stage _ (F.restrict X'.ι) ⟨x, A.mem_source⟩
    (Subtype.ext (Scheme.Hom.coe_resLE_apply f A.source_over_base ⟨x, A.mem_source⟩)) D' P' hqC htC
    (have := D'.oneStep.smooth; inferInstance) E.locally_finite_type E.quasi_coherent E.finite_type
    E.restricted_devissage (S.homOfLE hS') inferInstance p hsq hpy eF
  exact exists_etaleNeighborhood_completeDevissageAt_of_restrict A.source_over_base A.mem_source
    A.mem_base hl (.nonempty DJ)

omit hα

/-- Let `D` be a one-step dévissage of `F/X/S` at `x` with smooth scheme `Y` and let `α` be a map
from a free module to the direct image of the module of `D` on `Y` that is an isomorphism at the
generic point of the distinguished fibre. Let `Y ⟶ X₁` be an open immersion over `S` and let `F₁` be
a module on `X₁` with the cokernel of `α` as its restriction to `Y`. If `F₁` has a complete
dévissage at the distinguished point of `Y`, then `F` has one at `x` after elementary étale
neighbourhoods. -/
theorem exists_etaleNeighborhood_completeDevissageAt_of_cokernelDevissage {X S : Scheme.{u}}
    (f : X ⟶ S) (F : X.Modules) (x : X) [hlf : LocallyOfFiniteType f] [hqf : F.IsQuasicoherent]
    [htf : F.IsFiniteType] (D : OneStepDevissageAt f F x) (r : ℕ)
    (α : SheafOfModules.free (R := D.toOneStepDevissage.Y.ringCatSheaf) (ULift.{u} (Fin r)) ⟶
      (Scheme.Modules.pushforward D.toOneStepDevissage.π).obj D.toOneStepDevissage.G)
    (hα : IsIso ((Scheme.Modules.pullback (D.toOneStepDevissage.Y.fromSpecResidueField
      (D.toOneStepDevissage.g.fiberι (f x)
        D.toOneStepDevissage.fiberGenericPoint))).map α))
    {X₁ : Scheme.{u}} (f₁ : X₁ ⟶ S) (F₁ : X₁.Modules)
    (hl₁ : LocallyOfFiniteType f₁) (hq₁ : F₁.IsQuasicoherent) (ht₁ : F₁.IsFiniteType)
    (jY : D.toOneStepDevissage.Y ⟶ X₁) (hjY : IsOpenImmersion jY)
    (hjf : jY ≫ f₁ = D.toOneStepDevissage.g)
    (hcok : letI := hl₁; letI := hq₁; letI := ht₁
      Nonempty ((Scheme.Modules.pullback jY).obj F₁ ≅ cokernel α))
    (hCD : letI := hl₁; letI := hq₁; letI := ht₁
      Nonempty (CompleteDevissageAt f₁ F₁ (jY D.y))) :
    ∃ (U : EtaleNeighborhood X x) (V : EtaleNeighborhood S (f x)) (h : U.scheme ⟶ V.scheme),
      U.IsElementary ∧ V.IsElementary ∧ (U.toBase ≫ f = h ≫ V.toBase) ∧ (h U.point = V.point) ∧
        ∃ (hft : LocallyOfFiniteType h)
          (hq : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent)
          (hf : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType),
          letI : LocallyOfFiniteType h := hft
          letI : ((Scheme.Modules.pullback U.toBase).obj F).IsQuasicoherent := hq
          letI : ((Scheme.Modules.pullback U.toBase).obj F).IsFiniteType := hf
          Nonempty (CompleteDevissageAt h
            ((Scheme.Modules.pullback U.toBase).obj F) U.point) := by
  obtain ⟨eC⟩ := hcok
  obtain ⟨CD⟩ := hCD
  cases CD with
  | empty hzero =>
    exact exists_etaleNeighborhood_completeDevissageAt_of_isZero D hα
      (((Scheme.Modules.pullback jY).map_isZero hzero).of_iso eC.symm)
  | nonempty CD =>
    exact exists_etaleNeighborhood_completeDevissageAt_of_nonemptyCompleteDevissageAt D hα hjf eC CD

end AlgebraicGeometry

end
