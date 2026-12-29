/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/ShrinkingFinalTarget.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.Devissage.Complete.StageRestriction

/-!
# Prescribing the final target of a standard shrinking

A complete dévissage of `F/X/S` at `x` ends in a smooth scheme `Y_n` carrying a distinguished
point `y_n`. Given a principal open neighbourhood `W` of `y_n`, there is a standard shrinking of
the whole dévissage whose last smooth open is exactly `W` cut down to the new base.

## Main definitions

* `AlgebraicGeometry.finalTargetScheme` and `AlgebraicGeometry.finalTargetPoint`: the smooth
  scheme of the last stage of a pointed dévissage chain, and its distinguished point.
* `AlgebraicGeometry.FinalTargetIsBaseRestriction`: the assertion that the last smooth open of a
  standard restriction of a chain is a prescribed open cut down to the new base.
* `AlgebraicGeometry.ShrinkingPlan`: a choice of four principal opens at every stage of a chain,
  each stage's smooth open being the next stage's source open, and the last one being the
  prescribed open cut down to the base.

## Implementation notes

The construction is in two passes, and the reason is that the base shrinks as one walks *up* the
chain. The first pass, `AlgebraicGeometry.exists_shrinkingPlan`, descends to the last stage,
chooses the four opens there from the prescribed `W`, and then works back towards the first
stage: each earlier stage has to be shrunk so that its smooth open lies inside the source open
already chosen for the next one, and that shrinks the base again, so every plan already built
below has to be cut down to the new base. Cutting a plan down is cheap because a plan records
only opens and the global functions cutting them out.

The second pass, `AlgebraicGeometry.realizes_shrinkingPlan`, turns a plan into an actual chain of
stages over the base the plan ended with, by applying
`AlgebraicGeometry.exists_stageIsStandardRestriction_of_shrinkingOpens` at every stage and
feeding the comparison of the cokernels into the next one. The module of the restricted chain is
therefore not the restriction of the original module but any module isomorphic to it, which is
what the statement quantifies over.

## References

* [Stacks Project, Tag 05HM](https://stacks.math.columbia.edu/tag/05HM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### The last stage of a chain -/

/-- The smooth scheme of the last stage of a pointed dévissage chain. -/
def finalTargetScheme {S X : Scheme.{u}} {s : S} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x chain) : Scheme.{u} :=
  match P with
  | .last _ stage _ _ => stage.oneStep.Y
  | .more _ _ _ _ _ _ _ tail => finalTargetScheme tail

/-- The last smooth open of a stagewise standard restriction of a chain is the prescribed open
`W` cut down to the inverse image of the new base: at the last stage the range of the open
immersion of smooth schemes is `W ⊓ g_n ⁻¹ᵁ V`, and at an earlier stage the assertion is the one
for the rest of the chain. -/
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

/-! ### Plans -/

/-- A choice of four principal opens at every stage of a pointed dévissage chain: all the stages
are shrunk over the same base `S'`, the smooth open of each stage is the source open of the
next, and the smooth open of the last stage is the prescribed open `W` cut down to the inverse
image of `S'`. -/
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

/-- The distinguished point of a pointed stage lies over the image of the source point. -/
lemma pointedStage_map_y {X S : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {x : X}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : DevissageStage f F (f x)) (P : PointedDevissageStage f F (f x) x D) :
    D.oneStep.g P.y = f x := by
  cases D with
  | mk D r α η hη hα =>
    cases P with
    | mk A hA y hy =>
      cases hA
      cases hy
      exact A.g_y

/-- The base and source opens of the first stage of a plan are principal and contain the two
points, and the source open lies over the base open. -/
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

/-- Cutting a plan down to a smaller principal open of the base. -/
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
    refine ⟨A.restrict S'' a hS'' hsub hs'' (pointedStage_map_y D p), ?_⟩
    change A.Y' ⊓ D.oneStep.g ⁻¹ᵁ S'' = W ⊓ D.oneStep.g ⁻¹ᵁ S''
    rw [hA]
    exact (inf_assoc _ _ _).trans
      (congrArg (W ⊓ ·) (inf_eq_right.mpr fun _ h => hsub h))
  | @more X f F hl hq ht x D hqC htC hlY tail p pt ih =>
    subst s
    obtain ⟨A, At⟩ := A
    exact ⟨A.restrict S'' a hS'' hsub hs'' (pointedStage_map_y D p),
      ih At (pointedStage_map_y D p) hsub⟩

/-- **Stacks 05HM (2), second pass.** A plan is realised by an actual stagewise standard
restriction of the chain, whose last smooth open is the prescribed one. -/
lemma realizes_shrinkingPlan {S X : Scheme.{u}} {s : S} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x chain) {S' : S.Opens} {X' : X.Opens}
    {W : (finalTargetScheme P).Opens} (A : ShrinkingPlan P S' X' W) (hfx : f x = s)
    (hs : s ∈ S') (hx : x ∈ X') (hXS : X' ≤ f ⁻¹ᵁ S') (M : X'.toScheme.Modules)
    [M.IsQuasicoherent] [M.IsFiniteType] (eM : M ≅ F.restrict X'.ι) :
    letI := locallyOfFiniteType_resLE f S' X' hXS
    ∃ chain' : DevissageChain (⟨s, hs⟩ : S'.toScheme) X'.toScheme (f.resLE S' X' hXS) M
        inferInstance inferInstance inferInstance,
      ∃ P' : PointedDevissageChain (⟨s, hs⟩ : S'.toScheme) X'.toScheme (f.resLE S' X' hXS) M
          inferInstance inferInstance inferInstance ⟨x, hx⟩ chain',
        ∃ h : PointedChainIsStandardRestriction S'.ι X'.ι P P',
          FinalTargetIsBaseRestriction S'.ι S' P P' h W := by
  induction P generalizing S' with
  | @last X f F hl hq ht x D hzero p =>
    subst s
    have := locallyOfFiniteType_resLE f S' X' hXS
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
    have := locallyOfFiniteType_resLE f S' X' hXS
    obtain ⟨A, At⟩ := A
    obtain ⟨D', p', R, hp, hcart, hY, hjY, hg, hy⟩ :=
      exists_stageIsStandardRestriction_of_shrinkingOpens D p A M eM
    rcases D' with ⟨⟨Z, Y, i, π, g, G, hqG, htG, over, affX, affS, affZ, affY, closed, fp,
      emod, finite, smooth, irred, dim⟩, r, α, η, hη, hα⟩
    dsimp only at hY
    subst hY
    have hg' := eq_of_heq hg
    dsimp only at hg'
    subst hg'
    have hjY' := eq_of_heq hjY
    have hy' := eq_of_heq hy
    let D'' : DevissageStage (f.resLE S' X' hXS) M (⟨f x, hs⟩ : S'.toScheme) :=
      ⟨⟨Z, A.Y'.toScheme, i, π, D.oneStep.g.resLE S' A.Y' A.smooth_over_base, G, hqG, htG,
        over, affX, affS, affZ, affY, closed, fp, emod, finite, smooth, irred, dim⟩,
        r, α, η, hη, hα⟩
    have eC : D''.coker ≅ D.coker.restrict A.Y'.ι := by
      refine (cokernelIsoOfStageIsStandardRestriction R hcart).symm ≪≫ ?_
      rw [hjY']
      exact ((Scheme.Modules.restrictFunctorIsoPullback A.Y'.ι).app D.coker).symm
    have hqC' : D''.coker.IsQuasicoherent :=
      SheafOfModules.isQuasicoherent_of_iso eC.symm
        (inferInstanceAs ((D.coker.restrict A.Y'.ι).IsQuasicoherent))
    have htC' : D''.coker.IsFiniteType :=
      have := htC
      SheafOfModules.isFiniteType_of_iso eC.symm
        (DCAG.AlgebraicGeometry.CoherentTFAE.isFiniteType_restrict A.Y'.ι D.coker)
    have hlY' : LocallyOfFiniteType D''.oneStep.g :=
      locallyOfFiniteType_resLE D.oneStep.g S' A.Y' A.smooth_over_base
    obtain ⟨tail', pt', hrest, hfin⟩ := ih At (pointedStage_map_y D p) hs A.mem_smooth
      A.smooth_over_base D''.coker eC
    have htrans : ∃ pt'' : PointedDevissageChain (⟨f x, hs⟩ : S'.toScheme) D''.oneStep.Y
        D''.oneStep.g D''.coker hlY' hqC' htC' p'.y tail',
        ∃ h : PointedChainIsStandardRestriction S'.ι R.jY pt pt'',
          FinalTargetIsBaseRestriction S'.ι S' pt pt'' h W := by
      let Q (j : D''.oneStep.Y ⟶ D.oneStep.Y) (q : D''.oneStep.Y) : Prop :=
        ∃ pt'' : PointedDevissageChain (⟨f x, hs⟩ : S'.toScheme) D''.oneStep.Y D''.oneStep.g
          D''.coker hlY' hqC' htC' q tail',
          ∃ h : PointedChainIsStandardRestriction S'.ι j pt pt'',
            FinalTargetIsBaseRestriction S'.ι S' pt pt'' h W
      have hQ : Q A.Y'.ι ⟨p.y, A.mem_smooth⟩ := ⟨pt', hrest, hfin⟩
      exact Eq.mpr (congrArg₂ Q hjY' hy') hQ
    obtain ⟨pt'', hrest'', hfin''⟩ := htrans
    exact ⟨.more D'' hqC' htC' hlY' tail',
      .more _ D'' hqC' htC' hlY' tail' p' pt'', .more R hp hrest'',
      .more R hp hrest'' W hfin''⟩

end AlgebraicGeometry

end
