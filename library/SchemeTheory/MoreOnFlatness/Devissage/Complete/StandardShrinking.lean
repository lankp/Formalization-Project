/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/Devissage/Complete/StandardShrinking.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Devissage.Complete.Transport

/-!
# Standard shrinkings of a complete dévissage

A standard shrinking of a complete dévissage at a point consists of standard opens of the base, of
the source and of the schemes of every stage, containing the distinguished points, to which the
dévissage restricts.

## Main definitions

* `AlgebraicGeometry.StageIsStandardRestriction`: a stage is the restriction of another one to
  standard opens
* `AlgebraicGeometry.PointedStageIsStandardRestriction`,
  `AlgebraicGeometry.PointedChainIsStandardRestriction`: the same with distinguished points, for a
  stage and for a chain
* `AlgebraicGeometry.NonemptyCompleteDevissageAt.StandardShrinking`: a standard shrinking

## References

* [Stacks Project, Tag 05HL](https://stacks.math.columbia.edu/tag/05HL)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A stage of a complete dévissage is the restriction of another one to standard opens. -/
structure StageIsStandardRestriction {X S X' S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'}
    {F : X.Modules} {F' : X'.Modules} {s : S} {s' : S'}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    [LocallyOfFiniteType f'] [F'.IsQuasicoherent] [F'.IsFiniteType]
    (jS : S' ⟶ S) (jX : X' ⟶ X)
    (D : DevissageStage f F s) (D' : DevissageStage f' F' s') where
  /-- The shrunk closed subscheme inside the original one. -/
  jZ : D'.oneStep.Z ⟶ D.oneStep.Z
  /-- The shrunk smooth scheme inside the original one. -/
  jY : D'.oneStep.Y ⟶ D.oneStep.Y
  openImmersion_jZ : IsOpenImmersion jZ
  openImmersion_jY : IsOpenImmersion jY
  /-- A global function cutting out the shrunk closed subscheme. -/
  closed_section : Γ(D.oneStep.Z, ⊤)
  /-- A global function cutting out the shrunk smooth scheme. -/
  smooth_section : Γ(D.oneStep.Y, ⊤)
  /-- The shrunk closed subscheme is a standard open of the original one. -/
  closed_standard :
    haveI := openImmersion_jZ
    jZ.opensRange = D.oneStep.Z.basicOpen closed_section
  /-- The shrunk smooth scheme is a standard open of the original one. -/
  smooth_standard :
    haveI := openImmersion_jY
    jY.opensRange = D.oneStep.Y.basicOpen smooth_section
  /-- The closed immersion of the stage is the restriction of the original one. -/
  closed_comm : jZ ≫ D.oneStep.i = D'.oneStep.i ≫ jX
  /-- The finite morphism of the stage is the restriction of the original one. -/
  finite_comm : jZ ≫ D.oneStep.π = D'.oneStep.π ≫ jY
  /-- The structure morphism of the stage is the restriction of the original one. -/
  smooth_comm : jY ≫ D.oneStep.g = D'.oneStep.g ≫ jS
  /-- The module of the stage is the restriction of the original one. -/
  G_eq : D'.oneStep.G = (Scheme.Modules.pullback jZ).obj D.oneStep.G
  /-- The restriction has the same rank. -/
  rank_eq : D'.rank = D.rank
  /-- The free-module map of the stage is the restriction of the original one, under the
  canonical comparison of the restricted direct image with the direct image of the
  restriction, and the canonical identification of the restriction of a free module. -/
  alpha_restrict :
    (Scheme.Modules.pullback jY).map D.alpha ≫
        (AffinePushforward.baseChangeNatTrans finite_comm).app D.oneStep.G ≫
        (Scheme.Modules.pushforward D'.oneStep.π).map (eqToHom G_eq.symm) =
      (Scheme.Modules.pullbackFreeIso jY (ULift.{u} (Fin D.rank))).hom ≫
      SheafOfModules.freeMap (R := D'.oneStep.Y.ringCatSheaf)
        (fun i : ULift.{u} (Fin D.rank) => ULift.up (Fin.cast rank_eq.symm i.down)) ≫
        D'.alpha

/-- The distinguished points of the restriction of a stage to standard opens map to those of the
stage. -/
structure PointedStageIsStandardRestriction {X S X' S' : Scheme.{u}} {f : X ⟶ S}
    {f' : X' ⟶ S'} {F : X.Modules} {F' : X'.Modules} {s : S} {s' : S'}
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    [LocallyOfFiniteType f'] [F'.IsQuasicoherent] [F'.IsFiniteType]
    {x : X} {x' : X'} {D : DevissageStage f F s} {D' : DevissageStage f' F' s'}
    (jS : S' ⟶ S) (jX : X' ⟶ X) (pointed : PointedDevissageStage f F s x D)
    (pointed' : PointedDevissageStage f' F' s' x' D')
    (hstage : StageIsStandardRestriction jS jX D D') where
  x_eq : jX x' = x
  y_eq : hstage.jY pointed'.y = pointed.y
  /-- The distinguished point of the closed subscheme of the stage. -/
  z : D.oneStep.Z
  /-- The distinguished point of the closed subscheme of the restricted stage. -/
  z' : D'.oneStep.Z
  z_eq : hstage.jZ z' = z
  /-- `z` is the distinguished point of the closed subscheme recorded by `pointed`. -/
  z_is_pointed : HEq pointed.atPoint.z z
  /-- `z'` is the distinguished point of the closed subscheme recorded by `pointed'`. -/
  z'_is_pointed : HEq pointed'.atPoint.z z'

/-- Every stage of a chain with distinguished points is the restriction of the corresponding stage
of another one to standard opens, with the same distinguished points. -/
inductive PointedChainIsStandardRestriction {S S' : Scheme.{u}} {s : S} {s' : S'}
    (jS : S' ⟶ S) :
    {X : Scheme.{u}} → {f : X ⟶ S} → {F : X.Modules} → {hl : LocallyOfFiniteType f} →
      {hq : F.IsQuasicoherent} → {ht : F.IsFiniteType} →
      {X' : Scheme.{u}} → {f' : X' ⟶ S'} → {F' : X'.Modules} →
      {hl' : LocallyOfFiniteType f'} → {hq' : F'.IsQuasicoherent} →
      {ht' : F'.IsFiniteType} → (jX : X' ⟶ X) → {x : X} → {x' : X'} →
      {chain : DevissageChain s X f F hl hq ht} →
      {chain' : DevissageChain s' X' f' F' hl' hq' ht'} →
      PointedDevissageChain s X f F hl hq ht x chain →
      PointedDevissageChain s' X' f' F' hl' hq' ht' x' chain' → Prop where
  /-- The final stages correspond. -/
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
      (hpoint : PointedStageIsStandardRestriction jS jX P P' hstage) :
      PointedChainIsStandardRestriction jS jX (.last x D hz P) (.last x' D' hz' P')
  /-- A nonfinal stage corresponds, and so does the dévissage of its cokernel. -/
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
      (htail : PointedChainIsStandardRestriction jS hstage.jY Pt Pt') :
      PointedChainIsStandardRestriction jS jX (.more x D hqC htC hlY tail P Pt)
        (.more x' D' hqC' htC' hlY' tail' P' Pt')

namespace NonemptyCompleteDevissageAt

/-- A standard shrinking of a complete dévissage of `F/X/S` at `x`: standard opens of the base, of
the source and of the schemes of every stage, containing the distinguished points, such that the
restrictions are a complete dévissage at `x`. -/
@[stacks 05HL]
structure StandardShrinking {X S : Scheme.{u}} (f : X ⟶ S) (F : X.Modules) (x : X)
    [LocallyOfFiniteType f] [F.IsQuasicoherent] [F.IsFiniteType]
    (D : NonemptyCompleteDevissageAt f F x) where
  /-- The shrunk base. -/
  S' : S.Opens
  /-- The shrunk source. -/
  X' : X.Opens
  /-- A global function cutting out the shrunk base. -/
  base_section : Γ(S, ⊤)
  /-- A global function cutting out the shrunk source. -/
  source_section : Γ(X, ⊤)
  base_standard : S' = S.basicOpen base_section
  source_standard : X' = X.basicOpen source_section
  mem_base : f x ∈ S'
  mem_source : x ∈ X'
  source_over_base : X' ≤ f ⁻¹ᵁ S'
  /-- The restricted structure morphism. -/
  restricted_morphism : X'.toScheme ⟶ S'.toScheme
  restricted_morphism_eq : restricted_morphism = f.resLE S' X' source_over_base
  /-- The restricted structure morphism is locally of finite type. -/
  locally_finite_type : LocallyOfFiniteType restricted_morphism
  /-- The restriction of `F` to the shrunk source is quasi-coherent. -/
  quasi_coherent : (F.restrict X'.ι).IsQuasicoherent
  /-- The restriction of `F` to the shrunk source is of finite type. -/
  finite_type : (F.restrict X'.ι).IsFiniteType
  /-- The restricted system is a complete dévissage of `F|_{X'}/X'/S'` at `x`. -/
  restricted_devissage :
    @NonemptyCompleteDevissageAt _ _ restricted_morphism (F.restrict X'.ι) ⟨x, mem_source⟩
      locally_finite_type quasi_coherent finite_type
  /-- Every stage of the restricted dévissage is the restriction of the corresponding stage
  to standard opens, with the same distinguished points. -/
  restricted_stages : PointedChainIsStandardRestriction S'.ι X'.ι D.pointed
    restricted_devissage.pointed

end NonemptyCompleteDevissageAt

end AlgebraicGeometry

end
