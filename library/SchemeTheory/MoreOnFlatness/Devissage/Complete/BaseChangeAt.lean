/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/BaseChangeAt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Devissage.Complete.BaseChange
public import SchemeTheory.MoreOnFlatness.Devissage.OneStep.BaseChangeAt

/-!
# Base change of a complete dévissage at a point

Let $(S', s') → (S, s)$ be a morphism of pointed schemes with $S'$ affine that induces an
isomorphism of residue fields. The base change of a complete dévissage at a point over $s$ is a
complete dévissage at the point above it.

## Main definitions

* `AlgebraicGeometry.PointedStageIsBaseChange`, `AlgebraicGeometry.PointedChainIsBaseChange`: the
  distinguished points of a stage or of a chain map to those of a stage or a chain of which it is a
  base change

## Main results

* `AlgebraicGeometry.exists_completeDevissageAt_baseChange`: the distinguished points of a base
  change of a complete dévissage at a point

## References

* [Stacks Project, Tag 05HK](https://stacks.math.columbia.edu/tag/05HK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

section Stage

variable {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {F : X.Modules} {F' : X'.Modules}
  {s : S} {s' : S'} {h : S' ⟶ S}
  [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
  [LocallyOfFiniteType f'] [F'.IsQuasicoherent] [F'.IsFiniteType]

/-- The distinguished points of a stage that is a base change of another one map to the
distinguished points of the other one. -/
structure PointedStageIsBaseChange {x : X} {x' : X'} {D : DevissageStage f F s}
    {D' : DevissageStage f' F' s'} (h : S' ⟶ S) (pX : X' ⟶ X)
    (pointed : PointedDevissageStage f F s x D)
    (pointed' : PointedDevissageStage f' F' s' x' D')
    (hstage : StageIsBaseChange h pX D D') where
  x_eq : pX x' = x
  y_eq : hstage.pY pointed'.y = pointed.y
  /-- The distinguished point of the closed subscheme of the stage. -/
  z : D.oneStep.Z
  /-- The distinguished point of the closed subscheme of the base-changed stage. -/
  z' : D'.oneStep.Z
  z_eq : hstage.pZ z' = z
  /-- `z` is the distinguished point of the closed subscheme of the pointed stage. -/
  z_is_pointed : HEq pointed.atPoint.z z
  /-- `z'` is the distinguished point of the closed subscheme of the pointed base-changed stage. -/
  z'_is_pointed : HEq pointed'.atPoint.z z'

/-- Let a stage with distinguished points be given, and a base change of it along a cartesian square
whose lower morphism induces an isomorphism of residue fields. Then the base change has
distinguished points over the given ones. -/
private theorem exists_pointedStageIsBaseChange (hs : h s' = s)
    (hres : IsIso (h.residueFieldMap s')) {x : X} {x' : X'}
    {D : DevissageStage f F s} {D' : DevissageStage f' F' s'} (pX : X' ⟶ X)
    (hX : IsPullback pX f' f h) (P : PointedDevissageStage f F s x D)
    (hstage : StageIsBaseChange h pX D D') (hx : pX x' = x) (hxbase : f x = s)
    (hxbase' : f' x' = s') (eF : (Scheme.Modules.pullback pX).obj F ≅ F') :
    ∃ P' : PointedDevissageStage f' F' s' x' D',
      Nonempty (PointedStageIsBaseChange h pX P P' hstage) := by
  subst hxbase hxbase'
  obtain ⟨step, rank, alpha, η, hη, hα⟩ := D
  obtain ⟨atPoint, sameOneStep, y, sameY⟩ := P
  cases sameOneStep
  cases sameY
  obtain ⟨z', hz, hiz⟩ := Scheme.exists_preimage_of_isPullback hstage.x_square
    atPoint.z x' (by rw [atPoint.i_z, hx])
  obtain ⟨y', hy, hgy⟩ := Scheme.exists_preimage_of_isPullback hstage.y_square
    atPoint.y (f' x') (by rw [atPoint.g_y, hs])
  have hzs : D'.oneStep.g (D'.oneStep.π z') = f' x' := by
    rw [← Scheme.apply_eq_of_comp_eq D'.oneStep.over_base, hiz]
  obtain ⟨E, hE, hEz, hEy⟩ := atPoint.exists_of_isPullback hX eF hx hs hres D'.oneStep
    hstage.y_square hstage.x_square hstage.z_square hz hzs hy hgy
  exact ⟨⟨E, hE, y', hEy⟩, ⟨⟨hx, hy, atPoint.z, z', hz, .rfl, hEz⟩⟩⟩

end Stage

/-- The distinguished points of a chain that is a base change of another one map to those of the
other one. -/
inductive PointedChainIsBaseChange {S S' : Scheme.{u}} {s : S} {s' : S'} (h : S' ⟶ S) :
    {X : Scheme.{u}} → {f : X ⟶ S} → {F : X.Modules} → {hl : LocallyOfFiniteType f} →
      {hq : F.IsQuasicoherent} → {ht : F.IsFiniteType} →
      {X' : Scheme.{u}} → {f' : X' ⟶ S'} → {F' : X'.Modules} →
      {hl' : LocallyOfFiniteType f'} → {hq' : F'.IsQuasicoherent} →
      {ht' : F'.IsFiniteType} → (pX : X' ⟶ X) → {x : X} → {x' : X'} →
      {chain : DevissageChain s X f F hl hq ht} →
      {chain' : DevissageChain s' X' f' F' hl' hq' ht'} →
      PointedDevissageChain s X f F hl hq ht x chain →
      PointedDevissageChain s' X' f' F' hl' hq' ht' x' chain' → Prop where
  /-- The final stages correspond. -/
  | last {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {X' : Scheme.{u}} {f' : X' ⟶ S'}
      {F' : X'.Modules} [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent]
      [ht : F.IsFiniteType] [hl' : LocallyOfFiniteType f'] [hq' : F'.IsQuasicoherent]
      [ht' : F'.IsFiniteType] {pX : X' ⟶ X} {x : X} {x' : X'}
      {D : @DevissageStage X S f F s hl hq ht}
      {D' : @DevissageStage X' S' f' F' s' hl' hq' ht'}
      {hz : IsZero D.coker} {hz' : IsZero D'.coker}
      {P : @PointedDevissageStage X S f F s x hl hq ht D}
      {P' : @PointedDevissageStage X' S' f' F' s' x' hl' hq' ht' D'}
      (hstage : @StageIsBaseChange X S X' S' f f' F F' s s' hl hq ht hl' hq' ht' h pX D D')
      (hpoint : PointedStageIsBaseChange h pX P P' hstage) :
      PointedChainIsBaseChange h pX (.last x D hz P) (.last x' D' hz' P')
  /-- A nonfinal stage corresponds, and so does the dévissage of its cokernel. -/
  | more {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules} {X' : Scheme.{u}} {f' : X' ⟶ S'}
      {F' : X'.Modules} [hl : LocallyOfFiniteType f] [hq : F.IsQuasicoherent]
      [ht : F.IsFiniteType] [hl' : LocallyOfFiniteType f'] [hq' : F'.IsQuasicoherent]
      [ht' : F'.IsFiniteType] {pX : X' ⟶ X} {x : X} {x' : X'}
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
      (hstage : @StageIsBaseChange X S X' S' f f' F F' s s' hl hq ht hl' hq' ht' h pX D D')
      (hpoint : PointedStageIsBaseChange h pX P P' hstage)
      (htail : PointedChainIsBaseChange h hstage.pY Pt Pt') :
      PointedChainIsBaseChange h pX (.more x D hqC htC hlY tail P Pt)
        (.more x' D' hqC' htC' hlY' tail' P' Pt')

section Chain

variable {S S' : Scheme.{u}} {s : S} {s' : S'} {h : S' ⟶ S}

/-- A base change of a chain with distinguished points, along a cartesian square whose lower
morphism induces an isomorphism of residue fields, has distinguished points over the given ones. -/
private theorem exists_pointedChainIsBaseChange (hs : h s' = s)
    (hres : IsIso (h.residueFieldMap s')) {X : Scheme.{u}} {f : X ⟶ S} {F : X.Modules}
    {hl : LocallyOfFiniteType f} {hq : F.IsQuasicoherent} {ht : F.IsFiniteType} {x : X}
    {chain : DevissageChain s X f F hl hq ht}
    (P : PointedDevissageChain s X f F hl hq ht x chain) :
    ∀ {X' : Scheme.{u}} {f' : X' ⟶ S'} {F' : X'.Modules} {hl' : LocallyOfFiniteType f'}
      {hq' : F'.IsQuasicoherent} {ht' : F'.IsFiniteType}
      {chain' : DevissageChain s' X' f' F' hl' hq' ht'} (pX : X' ⟶ X) (x' : X'),
      IsPullback pX f' f h → ((Scheme.Modules.pullback pX).obj F ≅ F') →
      ChainIsBaseChange h pX chain chain' → pX x' = x → f x = s → f' x' = s' →
      ∃ P' : PointedDevissageChain s' X' f' F' hl' hq' ht' x' chain',
        PointedChainIsBaseChange h pX P P' := by
  induction P with
  | last x D hz Pstage =>
    intro X' f' F' hl' hq' ht' chain' pX x' hX eF hbc hx hxbase hxbase'
    cases hbc with
    | last hstage hz0 hz1 =>
      obtain ⟨P', ⟨hP'⟩⟩ :=
        exists_pointedStageIsBaseChange hs hres pX hX Pstage hstage hx hxbase hxbase' eF
      exact ⟨.last x' _ hz1 P', .last hstage hP'⟩
  | more x D hqC htC hlY tail Pstage Pt ih =>
    intro X' f' F' hl' hq' ht' chain' pX x' hX eF hbc hx hxbase hxbase'
    cases hbc with
    | more hstage htail =>
      obtain ⟨P', ⟨hP'⟩⟩ :=
        exists_pointedStageIsBaseChange hs hres pX hX Pstage hstage hx hxbase hxbase' eF
      obtain ⟨Pt', htail'⟩ := ih hstage.pY P'.y hstage.y_square
        (cokernelIsoOfStageIsBaseChange hstage) htail hP'.y_eq
        (Pstage.g_y hxbase) (P'.g_y hxbase')
      exact ⟨.more x' _ _ _ _ _ P' Pt', .more hstage hP' htail'⟩

/-- Let a cartesian square over `h : S' ⟶ S` with `S'` affine be given, where `h` induces an
isomorphism of residue fields at the image of `x'`. A base change of a nonempty complete dévissage
at the image of `x'` is a complete dévissage at `x'`, whose distinguished points map to the given
ones. -/
theorem exists_completeDevissageAt_baseChange {X X' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {F : X.Modules} {F' : X'.Modules} {x : X} {x' : X'} [IsAffine S']
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType] [LocallyOfFiniteType f']
    [F'.IsQuasicoherent] [F'.IsFiniteType] (hs : h (f' x') = f x)
    (hres : IsIso (h.residueFieldMap (f' x'))) (D : NonemptyCompleteDevissageAt f F x) (pX : X' ⟶ X)
    (hX : IsPullback pX f' f h) (eF : (Scheme.Modules.pullback pX).obj F ≅ F')
    (hx : pX x' = x) (D' : NonemptyCompleteDevissage f' F' (f' x'))
    (hbc : ChainIsBaseChange h pX D.toNonemptyCompleteDevissage.chain D'.chain) :
    ∃ DAt' : NonemptyCompleteDevissageAt f' F' x',
      DAt'.toNonemptyCompleteDevissage = D' ∧
        PointedChainIsBaseChange h pX D.pointed DAt'.pointed := by
  obtain ⟨P', hP'⟩ :=
    exists_pointedChainIsBaseChange hs hres D.pointed pX x' hX eF hbc hx rfl rfl
  exact ⟨⟨D', P'⟩, rfl, hP'⟩

end Chain

end AlgebraicGeometry

end
