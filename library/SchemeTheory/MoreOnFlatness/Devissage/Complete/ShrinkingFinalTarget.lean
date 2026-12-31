/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/ShrinkingFinalTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Devissage.Complete.StageRestriction

/-!
# Standard shrinkings of a complete dévissage with a given last open

Let $Y_n$ be the smooth scheme of the last stage of a complete dévissage at a point and let
$W ⊆ Y_n$ be open. A choice of four principal opens at every stage, with $W$ over the new base as
the last one, defines a standard shrinking.

## Main definitions

* `AlgebraicGeometry.finalTargetScheme`: the smooth scheme of the last stage
* `AlgebraicGeometry.FinalTargetIsBaseRestriction`: the last open of a restriction of a chain is the
  given one
* `AlgebraicGeometry.ShrinkingPlan`: four principal opens at every stage

## Main results

* `AlgebraicGeometry.realizes_shrinkingPlan`: the restriction of a chain to the opens of a plan
* `AlgebraicGeometry.NonemptyCompleteDevissageAt.exists_standardShrinking_of_shrinkingPlan`: the
  standard shrinking

## References

* [Stacks Project, Tag 05HM](https://stacks.math.columbia.edu/tag/05HM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The smooth scheme of the last stage of a chain with distinguished points. -/
def finalTargetScheme {S X : Scheme.{u}} {s : S} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x chain) : Scheme.{u} :=
  match P with
  | .last _ stage _ _ => stage.oneStep.Y
  | .more _ _ _ _ _ _ _ tail => finalTargetScheme tail

/-- The last open of a restriction of a chain is `W` over `V`: at the last stage, the image of the
smooth scheme is `W ⊓ g ⁻¹ᵁ V`. -/
inductive FinalTargetIsBaseRestriction {S S' : Scheme.{u}} {s : S} {s' : S'} (jS : S' ⟶ S)
    (V : S.Opens) :
    {X : Scheme.{u}} → {f : X ⟶ S} → {F : X.Modules} → {hl : LocallyOfFiniteType f} →
      {hq : F.IsQuasicoherent} → {ht : F.IsFiniteType} →
      {X' : Scheme.{u}} → {f' : X' ⟶ S'} → {F' : X'.Modules} →
      {hl' : LocallyOfFiniteType f'} → {hq' : F'.IsQuasicoherent} → {ht' : F'.IsFiniteType} →
      {jX : X' ⟶ X} → {x : X} → {x' : X'} →
      {chain : DevissageChain s X f F hl hq ht} →
      {chain' : DevissageChain s' X' f' F' hl' hq' ht'} →
      (P : PointedDevissageChain s X f F hl hq ht x chain) →
      (P' : PointedDevissageChain s' X' f' F' hl' hq' ht' x' chain') →
      PointedChainIsStandardRestriction jS jX P P' → (W : (finalTargetScheme P).Opens) →
      Prop where
  /-- At the last stage the range of the open immersion of smooth schemes is `W ⊓ g ⁻¹ᵁ V`. -/
  | last {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {X' : Scheme.{u}} {f' : X' ⟶ S'}
      {F' : X'.Modules} [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent]
      [ht : F.IsFiniteType] [hl' : LocallyOfFiniteType f'] [hq' : F'.IsQuasicoherent]
      [ht' : F'.IsFiniteType] {jX : X' ⟶ X} {x : X} {x' : X'}
      {D : @DevissageStage X S f F s hl hq ht}
      {D' : @DevissageStage X' S' f' F' s' hl' hq' ht'}
      {hz : IsZero D.coker} {hz' : IsZero D'.coker}
      {P : @PointedDevissageStage X S f F s x hl hq ht D}
      {P' : @PointedDevissageStage X' S' f' F' s' x' hl' hq' ht' D'}
      (hstage : StageIsStandardRestriction jS jX D D')
      (hpoint : PointedStageIsStandardRestriction jS jX P P' hstage) (W : D.oneStep.Y.Opens)
      (hW : letI := hstage.openImmersion_jY
        hstage.jY.opensRange = W ⊓ (D.oneStep.g ⁻¹ᵁ V)) :
      FinalTargetIsBaseRestriction jS V (.last x D hz P) (.last x' D' hz' P')
        (.last hstage hpoint) W
  /-- At an earlier stage the assertion is the one for the rest of the chain. -/
  | more {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {X' : Scheme.{u}} {f' : X' ⟶ S'}
      {F' : X'.Modules} [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent]
      [ht : F.IsFiniteType] [hl' : LocallyOfFiniteType f'] [hq' : F'.IsQuasicoherent]
      [ht' : F'.IsFiniteType] {jX : X' ⟶ X} {x : X} {x' : X'}
      {D : @DevissageStage X S f F s hl hq ht}
      {D' : @DevissageStage X' S' f' F' s' hl' hq' ht'}
      {hqC : D.coker.IsQuasicoherent} {htC : D.coker.IsFiniteType}
      {hlY : LocallyOfFiniteType D.oneStep.g} {hqC' : D'.coker.IsQuasicoherent}
      {htC' : D'.coker.IsFiniteType} {hlY' : LocallyOfFiniteType D'.oneStep.g}
      {tail : DevissageChain s D.oneStep.Y D.oneStep.g D.coker hlY hqC htC}
      {tail' : DevissageChain s' D'.oneStep.Y D'.oneStep.g D'.coker hlY' hqC' htC'}
      {P : @PointedDevissageStage X S f F s x hl hq ht D}
      {P' : @PointedDevissageStage X' S' f' F' s' x' hl' hq' ht' D'}
      {Pt : PointedDevissageChain s D.oneStep.Y D.oneStep.g D.coker hlY hqC htC P.y tail}
      {Pt' : PointedDevissageChain s' D'.oneStep.Y D'.oneStep.g D'.coker hlY' hqC' htC'
        P'.y tail'}
      (hstage : StageIsStandardRestriction jS jX D D')
      (hpoint : PointedStageIsStandardRestriction jS jX P P' hstage)
      (htail : PointedChainIsStandardRestriction jS hstage.jY Pt Pt')
      (W : (finalTargetScheme Pt).Opens)
      (hW : FinalTargetIsBaseRestriction jS V Pt Pt' htail W) :
      FinalTargetIsBaseRestriction jS V (.more x D hqC htC hlY tail P Pt)
        (.more x' D' hqC' htC' hlY' tail' P' Pt') (.more hstage hpoint htail) W

/-- Four principal opens for a shrinking at every stage of a chain with distinguished points, over
one open `S'` of the base, such that the open of the smooth scheme of a stage is the open of the
source of the next one and that of the last stage is `W ⊓ g ⁻¹ᵁ S'`. -/
def ShrinkingPlan {S X : Scheme.{u}} {s : S} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x chain) (S' : S.Opens) (X' : X.Opens)
    (W : (finalTargetScheme P).Opens) : Type u :=
  match P with
  | .last x D _ p =>
      { A : D.oneStep.ShrinkingOpens x p.y S' X' // A.Y' = W ⊓ D.oneStep.g ⁻¹ᵁ S' }
  | .more x D _ _ _ _ p tail =>
      (A : D.oneStep.ShrinkingOpens x p.y S' X') × ShrinkingPlan tail S' A.Y' W

/-- The opens of the base and of the source of a plan are principal, contain the images of the point
and the point, and lie over one another. -/
lemma ShrinkingPlan.exists_sections {S X : Scheme.{u}} {s : S} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    {P : PointedDevissageChain s X f F hl hq ht x chain} {S' : S.Opens} {X' : X.Opens}
    {W : (finalTargetScheme P).Opens} (A : ShrinkingPlan P S' X' W) :
    ∃ a : Γ(S, ⊤), ∃ b : Γ(X, ⊤), S' = S.basicOpen a ∧ X' = X.basicOpen b ∧ f x ∈ S' ∧
      x ∈ X' ∧ X' ≤ f ⁻¹ᵁ S' := by
  cases P with
  | last x D hz p =>
    exact ⟨A.val.base_section, A.val.source_section, A.val.base_standard, A.val.source_standard,
      A.val.mem_base, A.val.mem_source, A.val.source_over_base⟩
  | more x D hqC htC hlY tail p pt =>
    exact ⟨A.1.base_section, A.1.source_section, A.1.base_standard, A.1.source_standard,
      A.1.mem_base, A.1.mem_source, A.1.source_over_base⟩

/-- The intersection of the opens of a plan with the inverse images of a smaller principal open of
the base. -/
def ShrinkingPlan.restrict {S X : Scheme.{u}} {s : S} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x chain) {S' : S.Opens} {X' : X.Opens}
    {W : (finalTargetScheme P).Opens} (A : ShrinkingPlan P S' X' W) (hfx : f x = s)
    (S'' : S.Opens) (a : Γ(S, ⊤)) (hS'' : S'' = S.basicOpen a) (hsub : S'' ≤ S')
    (hs'' : s ∈ S'') : ShrinkingPlan P S'' (X' ⊓ f ⁻¹ᵁ S'') W := by
  induction P generalizing S' with
  | @last X f F hl hq ht x D hzero p =>
    subst s
    obtain ⟨A, hA⟩ := A
    refine ⟨A.restrict S'' a hS'' hsub hs'' (p.g_y rfl), ?_⟩
    change A.Y' ⊓ D.oneStep.g ⁻¹ᵁ S'' = W ⊓ D.oneStep.g ⁻¹ᵁ S''
    rw [hA]
    exact (inf_assoc _ _ _).trans
      (congrArg (W ⊓ ·) (inf_eq_right.mpr fun _ h => hsub h))
  | @more X f F hl hq ht x D hqC htC hlY tail p pt ih =>
    subst s
    obtain ⟨A, At⟩ := A
    exact ⟨A.restrict S'' a hS'' hsub hs'' (p.g_y rfl),
      ih At (p.g_y rfl) hsub⟩

/-- Let every module isomorphic to the restriction of `C` to `Y'` have a chain with distinguished
points that is a restriction of the chain `P` of `C`. Then so has every module isomorphic to the
inverse image of `C` under a morphism heterogeneously equal to the inclusion of `Y'`. -/
private lemma exists_restriction_of_heq {S S' Z : Scheme.{u}} {s : S} {s' : S'} {jS : S' ⟶ S}
    {V : S.Opens} {g : Z ⟶ S} {C : Z.Modules} {hl : LocallyOfFiniteType g} {hq : C.IsQuasicoherent}
    {ht : C.IsFiniteType} {z : Z} {chain : DevissageChain s Z g C hl hq ht}
    {P : PointedDevissageChain s Z g C hl hq ht z chain} {W : (finalTargetScheme P).Opens}
    {Y' : Z.Opens} {g' : Y'.toScheme ⟶ S'} {y' : Y'.toScheme} (hl' : LocallyOfFiniteType g')
    (H : ∀ (M : Y'.toScheme.Modules) [hqM : M.IsQuasicoherent] [htM : M.IsFiniteType],
      (M ≅ C.restrict Y'.ι) →
      ∃ (chain' : DevissageChain s' Y'.toScheme g' M hl' hqM htM)
        (P' : PointedDevissageChain s' Y'.toScheme g' M hl' hqM htM y' chain')
        (h : PointedChainIsStandardRestriction jS Y'.ι P P'),
        FinalTargetIsBaseRestriction jS V P P' h W)
    {Y : Scheme.{u}} (hY : Y = Y'.toScheme) {g'' : Y ⟶ S'} (hg : HEq g'' g') {j : Y ⟶ Z}
    (hj : HEq j Y'.ι) {y : Y} (hy : HEq y y') {M : Y.Modules}
    (eM : (Scheme.Modules.pullback j).obj C ≅ M) :
    ∃ (hl'' : LocallyOfFiniteType g'') (hqM : M.IsQuasicoherent) (htM : M.IsFiniteType)
      (chain' : DevissageChain s' Y g'' M hl'' hqM htM)
      (P' : PointedDevissageChain s' Y g'' M hl'' hqM htM y chain')
      (h : PointedChainIsStandardRestriction jS j P P'),
      FinalTargetIsBaseRestriction jS V P P' h W := by
  subst hY
  cases hg
  cases hj
  cases hy
  have hqM : M.IsQuasicoherent := SheafOfModules.isQuasicoherent_of_iso eM
    (DCAG.Modules.isQuasicoherent_pullback Y'.ι C hq)
  have htM : M.IsFiniteType := SheafOfModules.isFiniteType_of_iso eM
    (SheafOfModules.pullback_isFiniteType Y'.ι.toLRSHom.toShHom C)
  exact ⟨hl', hqM, htM,
    H M (eM.symm ≪≫ ((Scheme.Modules.restrictFunctorIsoPullback Y'.ι).app C).symm)⟩

/-- The opens of a plan define a restriction of the chain, whose last open is the given one, for
every module isomorphic to the restriction of `F`. -/
lemma realizes_shrinkingPlan {S X : Scheme.{u}} {s : S} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x chain) {S' : S.Opens} {X' : X.Opens}
    {W : (finalTargetScheme P).Opens} (A : ShrinkingPlan P S' X' W) (hfx : f x = s)
    (hs : s ∈ S') (hx : x ∈ X') (hXS : X' ≤ f ⁻¹ᵁ S') (M : X'.toScheme.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (eM : M ≅ F.restrict X'.ι) :
    ∃ chain' : DevissageChain (⟨s, hs⟩ : S'.toScheme) X'.toScheme (f.resLE S' X' hXS) M
        inferInstance inferInstance inferInstance,
      ∃ P' : PointedDevissageChain (⟨s, hs⟩ : S'.toScheme) X'.toScheme (f.resLE S' X' hXS) M
          inferInstance inferInstance inferInstance ⟨x, hx⟩ chain',
        ∃ h : PointedChainIsStandardRestriction S'.ι X'.ι P P',
          FinalTargetIsBaseRestriction S'.ι S' P P' h W := by
  induction P generalizing S' with
  | @last X f F hl hq ht x D hzero p =>
    subst s
    obtain ⟨A, hA⟩ := A
    obtain ⟨D', p', R, hp, hcart, hY, hjY, hg, hy⟩ :=
      exists_stageIsStandardRestriction_of_shrinkingOpens D p A M eM
    have hz' := isZero_coker_of_stageIsStandardRestriction R hcart hzero
    refine ⟨.last D' hz', .last _ D' hz' p', .last R hp,
      FinalTargetIsBaseRestriction.last R hp W ?_⟩
    have := R.openImmersion_jY
    exact (opensRange_eq_of_heq_ι A.Y' R.jY hY hjY).trans hA
  | @more X f F hl hq ht x D hqC htC hlY tail p pt ih =>
    subst s
    obtain ⟨A, At⟩ := A
    obtain ⟨D', p', R, hp, hcart, hY, hjY, hg, hy⟩ :=
      exists_stageIsStandardRestriction_of_shrinkingOpens D p A M eM
    obtain ⟨hlY', hqC', htC', tail', pt', hrest, hfin⟩ := exists_restriction_of_heq
      (inferInstanceAs (LocallyOfFiniteType (D.oneStep.g.resLE S' A.Y' A.smooth_over_base)))
      (fun M _ _ eM ↦ ih At (p.g_y rfl) hs A.mem_smooth A.smooth_over_base M eM) hY hg hjY hy
      (cokernelIsoOfStageIsStandardRestriction R hcart)
    exact ⟨.more D' hqC' htC' hlY' tail', .more _ D' hqC' htC' hlY' tail' p' pt',
      .more R hp hrest, .more R hp hrest W hfin⟩

/-- A plan for a nonempty complete dévissage at `x` defines a standard shrinking with the opens of
the plan. -/
theorem NonemptyCompleteDevissageAt.exists_standardShrinking_of_shrinkingPlan {X S : Scheme.{u}}
    {f : X ⟶ S} {F : X.Modules} {x : X} [LocallyOfFiniteType f] [F.IsQuasicoherent]
    [F.IsFiniteType] (D : NonemptyCompleteDevissageAt f F x) {S' : S.Opens} {X' : X.Opens}
    {W : (finalTargetScheme D.pointed).Opens} (A : ShrinkingPlan D.pointed S' X' W) :
    ∃ E : NonemptyCompleteDevissageAt.StandardShrinking f F x D, E.S' = S' ∧ E.X' = X' := by
  obtain ⟨b, c, hb, hc, hs, hx, hXS⟩ := A.exists_sections
  have hlf : LocallyOfFiniteType (f.resLE S' X' hXS) := inferInstance
  have hft : (F.restrict X'.ι).IsFiniteType :=
    DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict X'.ι F
  obtain ⟨chain', P', h, -⟩ :=
    realizes_shrinkingPlan D.pointed A rfl hs hx hXS (F.restrict X'.ι) (Iso.refl _)
  have hpt : f.resLE S' X' hXS ⟨x, hx⟩ = (⟨f x, hs⟩ : S'.toScheme) :=
    Subtype.ext (Scheme.Hom.coe_resLE_apply f hXS ⟨x, hx⟩)
  generalize (⟨f x, hs⟩ : S'.toScheme) = t at chain' P' h hpt
  subst hpt
  exact ⟨{ S' := S', X' := X', base_section := b, source_section := c, base_standard := hb
           source_standard := hc, mem_base := hs, mem_source := hx, source_over_base := hXS
           restricted_morphism := f.resLE S' X' hXS, restricted_morphism_eq := rfl
           locally_finite_type := hlf, quasi_coherent := inferInstance, finite_type := hft
           restricted_devissage := ⟨⟨chain'⟩, P'⟩, restricted_stages := h }, rfl, rfl⟩

end AlgebraicGeometry

end
