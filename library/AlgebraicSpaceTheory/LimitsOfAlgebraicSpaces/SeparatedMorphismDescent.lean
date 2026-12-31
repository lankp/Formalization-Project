/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/SeparatedMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescentToLimitSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget

/-!
# Separatedness of a morphism descends to a stage of a limit

The sources `X_i` of the base changes of `f₀ : X₀ ⟶ Y₀` are a system over `Y₀` with limit `X`.

## Main definitions

* `MorphismDescentSituation.Stages`: the stages after the one of `f₀`.
* `MorphismDescentSituation.baseDescentSituation`, `stagesSourceDescentSituation`: the systems of
  the `B_i` and of the `X_i`.

## Main results

* `MorphismDescentSituation.exists_isSeparated_mapAt_of_isSeparated_mapLimit`: if the base change
  of `f₀` to the limit is separated, then so is its base change to a stage.

## References

* [Stacks Project, Tag 0851](https://stacks.math.columbia.edu/tag/0851)
* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 086X](https://stacks.math.columbia.edu/tag/086X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe u

/-- The elements `≥ a` of a directed preorder are directed. -/
instance isDirected_subtype_le {α : Type*} [Preorder α] [IsDirected α (· ≤ ·)] (a : α) :
    IsDirected {x : α // a ≤ x} (· ≤ ·) := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨m, hxm, hym⟩ := exists_ge_ge x.1 y.1
  exact ⟨⟨m, x.2.trans hxm⟩, hxm, hym⟩

namespace AlgebraicGeometry.Space

/-- The source of an affine morphism to a quasi-compact and quasi-separated algebraic space is
quasi-compact and quasi-separated. -/
private theorem isQuasiCompactSpace_and_quasiSeparated_of_isAffineHom
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hf : IsAffineHom B S hS f)
    (hYc : IsQuasiCompactSpace B S hS Y) (hYs : IsAbsolutelyQuasiSeparated B S hS Y) :
    IsQuasiCompactSpace B S hS X ∧ IsAbsolutelyQuasiSeparated B S hS X :=
  ⟨isQuasiCompactSpace_source_of_isQuasiCompact B S hS hY hYc
      (isQuasiCompact_of_isAffineHom B S hS f hX hY hf),
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hX hYs
      (isQuasiSeparated_of_isSeparated B S hS (isSeparated_of_isAffineHom B S hS f hX hY hf))⟩

namespace MorphismDescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I)

/-- The indices of the stages after `B₀`. -/
abbrev Stages : Type u := {i : I // D.initial ≤ i}

/-- The inclusion of the stages in the index set. -/
def stagesInclusion : D.Stages ⥤ I := (Subtype.mono_coe fun i ↦ D.initial ≤ i).functor

/-- The inclusion of the stages is final. -/
instance stagesInclusion_final : (stagesInclusion D).Final := by
  refine (Monotone.final_functor_iff (Subtype.mono_coe fun i ↦ D.initial ≤ i)).2 fun k ↦ ?_
  obtain ⟨m, h₀, hk⟩ := exists_ge_ge D.initial k
  exact ⟨⟨m, h₀⟩, hk⟩

/-- The system of the stages `B_i`. -/
noncomputable def stagesBase : D.Stagesᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  (stagesInclusion D).op ⋙ D.base

/-- The morphisms `B_i ⟶ B₀` commute with the transition morphisms. -/
theorem stagesBase_map_comp_baseAtToInitial {j k : D.Stagesᵒᵖ} (φ : j ⟶ k) :
    (stagesBase D).map φ ≫ D.baseAtToInitial k.unop.1 k.unop.2 =
      D.baseAtToInitial j.unop.1 j.unop.2 :=
  (D.base.map_comp ((stagesInclusion D).op.map φ) (homOfLE k.unop.2).op).symm.trans
    (congrArg D.base.map (Subsingleton.elim _ _))

/-- The morphisms `B_i ⟶ B₀` as a natural transformation. -/
noncomputable def stagesBaseToInitial :
    stagesBase D ⟶ (Functor.const D.Stagesᵒᵖ).obj (D.base.obj (op D.initial)) where
  app j := D.baseAtToInitial j.unop.1 j.unop.2
  naturality {_ _} φ :=
    (stagesBase_map_comp_baseAtToInitial D φ).trans (Category.comp_id _).symm

/-- The limit `B` as a cone over the stages. -/
noncomputable def stagesBaseCone : Cone (stagesBase D) :=
  (limit.cone D.base).whisker (stagesInclusion D).op

/-- The cone over the stages is a limit. -/
noncomputable def isLimitStagesBaseCone : IsLimit (stagesBaseCone D) :=
  (Functor.Initial.isLimitWhiskerEquiv (stagesInclusion D).op (limit.cone D.base)).symm
    (limit.isLimit D.base)

/-- The morphism `B ⟶ B₀` factors through the stages. -/
theorem stagesBaseCone_π_comp (j : D.Stagesᵒᵖ) :
    (stagesBaseCone D).π.app j ≫ (stagesBaseToInitial D).app j =
      limit.π D.base (op D.initial) :=
  limit.w D.base (homOfLE j.unop.2).op

/-- The system of the stages of a system that is small for the site is small for the site. -/
theorem isSiteSmall_stagesBase (hb : IsSiteSmall B S hS D.base) :
    IsSiteSmall B S hS (stagesBase D) := by
  rcases hb with ⟨hI, -⟩ | hmono
  · rw [Cardinal.mk_congr (show Iᵒᵖ ≃ I from ⟨unop, op, fun _ ↦ rfl, fun _ ↦ rfl⟩)] at hI
    exact .of_lt_cof_op (lt_of_le_of_lt (mk_subtype_le _) hI)
  · exact .of_mono fun {_ _} φ ↦ hmono _

/-- The stages are quasi-compact. -/
theorem isQuasiCompactSpace_base (j : D.Stages) :
    IsQuasiCompactSpace B S hS (D.base.obj (op j.1)) :=
  (isQuasiCompactSpace_and_quasiSeparated_of_isAffineHom
    (D.baseAtToInitial j.1 j.2) (D.base_isAlgebraicSpace j.1) (D.base_isAlgebraicSpace D.initial)
    (D.transition_affine (homOfLE j.2).op) D.base₀_quasiCompact D.base₀_quasiSeparated).1

/-- The stages are quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_base (j : D.Stages) :
    IsAbsolutelyQuasiSeparated B S hS (D.base.obj (op j.1)) :=
  (isQuasiCompactSpace_and_quasiSeparated_of_isAffineHom
    (D.baseAtToInitial j.1 j.2) (D.base_isAlgebraicSpace j.1) (D.base_isAlgebraicSpace D.initial)
    (D.transition_affine (homOfLE j.2).op) D.base₀_quasiCompact D.base₀_quasiSeparated).2

/-- The stages `B_i` as a descent situation. -/
noncomputable def baseDescentSituation : DescentSituation B S hS D.Stages where
  system := stagesBase D
  algebraicSpace j := D.base_isAlgebraicSpace j.1
  transition_affine _ := D.transition_affine _
  quasiCompact j := D.isQuasiCompactSpace_base j
  quasiSeparated j := D.isAbsolutelyQuasiSeparated_base j
  limitCone := stagesBaseCone D
  isLimit := isLimitStagesBaseCone D
  limitAlgebraicSpace := D.limit_isAlgebraicSpace
  base := ⟨D.initial, le_rfl⟩

/-- The morphism `B ⟶ B₀` is affine, if the system is small for the site. -/
theorem isAffineHom_limit_π_initial (hb : IsSiteSmall B S hS D.base) :
    IsAffineHom B S hS (limit.π D.base (op D.initial)) :=
  (baseDescentSituation D).isAffineHom_limitCone_π_of_isSiteSmall (D.isSiteSmall_stagesBase hb)
    (op ⟨D.initial, le_rfl⟩)

/-- The system of the sources `X_i`. -/
noncomputable def stagesSourceSystem : D.Stagesᵒᵖ ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u :=
  baseChangeOverSystem B S hS (stagesBase D) (stagesBaseToInitial D) D.sourceToBase

/-- The system of the `X_i` is small for the site if the system of the `B_i` is. -/
theorem isSiteSmall_stagesSourceSystem (hb : IsSiteSmall B S hS D.base) :
    IsSiteSmall B S hS (stagesSourceSystem D) :=
  isSiteSmall_baseChangeOverSystem B S hS (stagesBase D) (stagesBaseToInitial D) D.sourceToBase
    (D.isSiteSmall_stagesBase hb)

/-- The source `X` of the base change to the limit as a cone over the `X_i`. -/
noncomputable def sourceCone : Cone (stagesSourceSystem D) :=
  baseChangeOverCone B S hS (stagesBase D) (stagesBaseToInitial D) D.sourceToBase
    (stagesBaseCone D) (limit.π D.base (op D.initial)) (stagesBaseCone_π_comp D)

/-- The sources `X_i` as a descent situation with limit `X`. -/
noncomputable def stagesSourceDescentSituation : DescentSituation B S hS D.Stages where
  system := stagesSourceSystem D
  algebraicSpace j := isAlgebraicSpace_pullback B S hS _ _
    (D.base_isAlgebraicSpace j.1) D.source₀_isAlgebraicSpace
    (D.base_isAlgebraicSpace D.initial)
  transition_affine {j k} φ := isAffineHom_of_isPullback
    (isPullback_baseChangeOverMap B S hS ((stagesBaseToInitial D).app j)
      ((stagesBaseToInitial D).app k) ((stagesBase D).map φ) (by simp) D.sourceToBase).flip
    (D.transition_affine _)
  quasiCompact j := isQuasiCompactSpace_pullback B S hS _ D.sourceToBase
    (D.base_isAlgebraicSpace j.1) (D.base_isAlgebraicSpace D.initial)
    (D.isQuasiCompactSpace_base j) D.source₀_quasiCompact D.base₀_quasiSeparated
  quasiSeparated j := isAbsolutelyQuasiSeparated_pullback B S hS _ D.sourceToBase
    (D.base_isAlgebraicSpace j.1) D.source₀_isAlgebraicSpace
    (D.base_isAlgebraicSpace D.initial)
    (D.isAbsolutelyQuasiSeparated_base j) D.source₀_quasiSeparated
  limitCone := sourceCone D
  isLimit := isLimitBaseChangeOverCone B S hS (stagesBase D) (stagesBaseToInitial D)
    D.sourceToBase (stagesBaseCone D) (limit.π D.base (op D.initial))
    (stagesBaseCone_π_comp D) (isLimitStagesBaseCone D)
  limitAlgebraicSpace := D.sourceLimit_isAlgebraicSpace
  base := ⟨D.initial, le_rfl⟩

/-- The morphisms `X_i ⟶ Y₀`. -/
noncomputable def sourceToTargetInitial :
    stagesSourceSystem D ⟶ (Functor.const D.Stagesᵒᵖ).obj D.target₀ where
  app j := pullback.snd ((stagesBaseToInitial D).app j) D.sourceToBase ≫ D.map₀
  naturality {_ _} φ :=
    ((Category.assoc _ _ _).symm.trans
      (congrArg (fun x ↦ x ≫ D.map₀) (baseChangeOverSystem_map_snd B S hS (stagesBase D)
        (stagesBaseToInitial D) D.sourceToBase φ))).trans (Category.comp_id _).symm

/-- The morphism `X ⟶ Y₀`. -/
noncomputable def sourceLimitToTargetInitial : D.sourceLimit ⟶ D.target₀ :=
  pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase ≫ D.map₀

/-- The morphism `X ⟶ Y₀` factors through the `X_i`. -/
theorem sourceCone_π_comp (j : D.Stagesᵒᵖ) :
    (sourceCone D).π.app j ≫ (sourceToTargetInitial D).app j = sourceLimitToTargetInitial D :=
  (Category.assoc _ _ _).symm.trans
    (congrArg (fun x ↦ x ≫ D.map₀)
      (baseChangeOverMap_snd B S hS (limit.π D.base (op D.initial))
        ((stagesBaseToInitial D).app j) ((stagesBaseCone D).π.app j)
        (stagesBaseCone_π_comp D j) D.sourceToBase))

/-- The morphism `Y ⟶ Y₀` is affine, if the system is small for the site. -/
theorem isAffineHom_targetLimit_snd (hb : IsSiteSmall B S hS D.base) :
    IsAffineHom B S hS (pullback.snd (limit.π D.base (op D.initial)) D.targetToBase) :=
  isAffineHom_of_isPullback D.targetLimit_isPullback (isAffineHom_limit_π_initial D hb)

/-- If the base change of `f₀` to the limit is separated, then so is its base change to a stage, if
the system is small for the site. -/
@[sga "3 VIB 10.1" "partial"]
theorem exists_isSeparated_mapAt_of_isSeparated_mapLimit (hb : IsSiteSmall B S hS D.base)
    (hf : IsSeparated B S hS D.mapLimit) :
    ∃ (i : I) (hi : D.initial ≤ i), IsSeparated B S hS (D.mapAt i hi) := by
  have hcomp : IsSeparated B S hS (sourceLimitToTargetInitial D) := by
    have h := isSeparated_comp B S hS D.mapLimit
      (pullback.snd (limit.π D.base (op D.initial)) D.targetToBase) hf
      (isSeparated_of_isAffineHom B S hS _ D.targetLimit_isAlgebraicSpace
        D.target₀_isAlgebraicSpace (isAffineHom_targetLimit_snd D hb))
    rwa [D.mapLimit_snd] at h
  obtain ⟨i, -, hi⟩ := DescentSituation.exists_isSeparated_system_app_of_isSiteSmall B S hS
    (stagesSourceDescentSituation D) (D.isSiteSmall_stagesSourceSystem hb)
    D.target₀_isAlgebraicSpace
    D.target₀_quasiSeparated (sourceToTargetInitial D) (sourceLimitToTargetInitial D)
    (sourceCone_π_comp D) hcomp
  refine ⟨i.1, i.2, isSeparated_of_comp B S hS (D.mapAt i.1 i.2)
    (pullback.snd (D.baseAtToInitial i.1 i.2) D.targetToBase) ?_⟩
  rw [D.mapAt_snd]
  exact hi i le_rfl

end MorphismDescentSituation

namespace MorphismDescentSystem

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSystem B S hS I)

/-- There are fewer stages than the cofinality of the cutoff. -/
theorem mk_stages_lt : #D.Stages < B.cutoff.ord.cof :=
  (mk_subtype_le _).trans_lt D.indexSize

/-- If the base change of `f₀` to the limit is separated, then so is its base change to a stage. -/
@[stacks 0851]
theorem exists_isSeparated_mapAt_of_isSeparated_mapLimit (hf : IsSeparated B S hS D.mapLimit) :
    ∃ (i : I) (hi : D.initial ≤ i), IsSeparated B S hS (D.mapAt i hi) :=
  D.toMorphismDescentSituation.exists_isSeparated_mapAt_of_isSeparated_mapLimit
    (IsSiteSmall.of_lt_cof_op D.indexSize) hf

end MorphismDescentSystem

end AlgebraicGeometry.Space
