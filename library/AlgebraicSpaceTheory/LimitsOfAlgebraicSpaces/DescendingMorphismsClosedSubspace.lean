/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingMorphismsClosedSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Restriction of a morphism in a limit to a closed subspace of the source

Let `B = lim B_i` be a directed limit of algebraic spaces with affine transition morphisms, and
`f₀ : X₀ ⟶ Y₀` a morphism of quasi-compact and quasi-separated algebraic spaces over a stage `B₀`.
For a closed subspace `W` of `X₀` the restriction `W ⟶ Y₀` is again such a morphism.  Its base
changes are the restrictions of those of `f₀` to the closed subspaces `W_i = B_i ×_{B₀} W` of the
`X_i` and `B ×_{B₀} W` of `X`.

## Main definitions

* `AlgebraicGeometry.Space.MorphismDescentSituation.restrictSource`: the limit with `W ⟶ Y₀` in
  place of `f₀`.
* `AlgebraicGeometry.Space.MorphismDescentSituation.restrictSourceAtHom`,
  `AlgebraicGeometry.Space.MorphismDescentSituation.restrictSourceLimitHom`: the closed immersions
  `W_i ⟶ X_i` and `B ×_{B₀} W ⟶ X`.

## Main results

* `AlgebraicGeometry.Space.MorphismDescentSituation.restrictSource_mapAt`,
  `AlgebraicGeometry.Space.MorphismDescentSituation.restrictSource_mapLimit`

## References

* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space.MorphismDescentSituation

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]
  (D : MorphismDescentSituation B S hS I) (W : Subfunctor D.source₀)
  (hW : IsAlgebraicSpace B S hS W.toFunctor) (hWci : IsClosedImmersion B S hS W.ι)

/-- The limit of `D` with the restriction `W ⟶ Y₀` of `f₀` to a closed subspace `W` of `X₀`. -/
noncomputable def restrictSource : MorphismDescentSituation B S hS I where
  __ := D
  source₀ := W.toFunctor
  sourceToBase := W.ι ≫ D.sourceToBase
  map₀ := W.ι ≫ D.map₀
  map₀_over := by rw [Category.assoc, D.map₀_over]
  source₀_isAlgebraicSpace := hW
  source₀_quasiCompact :=
    isQuasiCompactSpace_of_isClosedImmersion B S hS D.source₀_quasiCompact W.ι hWci
  source₀_quasiSeparated :=
    isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hW D.source₀_quasiSeparated
      (isQuasiSeparated_of_isClosedImmersion B S hS hWci)

/-! ### The stages -/

/-- The morphism `B_i ×_{B₀} W ⟶ X_i`. -/
noncomputable def restrictSourceAtHom (i : I) (hi : D.initial ≤ i) :
    (D.restrictSource W hW hWci).sourceAt i hi ⟶ D.sourceAt i hi :=
  pullback.lift (pullback.fst (D.baseAtToInitial i hi) (W.ι ≫ D.sourceToBase))
    (pullback.snd (D.baseAtToInitial i hi) (W.ι ≫ D.sourceToBase) ≫ W.ι)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- The morphism `B_i ×_{B₀} W ⟶ X_i` commutes with the projections to `B_i`. -/
theorem restrictSourceAtHom_fst (i : I) (hi : D.initial ≤ i) :
    D.restrictSourceAtHom W hW hWci i hi ≫ pullback.fst (D.baseAtToInitial i hi) D.sourceToBase =
      pullback.fst (D.baseAtToInitial i hi) (W.ι ≫ D.sourceToBase) :=
  pullback.lift_fst _ _ _

/-- The morphism `B_i ×_{B₀} W ⟶ X_i` is over the inclusion `W ⟶ X₀`. -/
theorem restrictSourceAtHom_snd (i : I) (hi : D.initial ≤ i) :
    D.restrictSourceAtHom W hW hWci i hi ≫ pullback.snd (D.baseAtToInitial i hi) D.sourceToBase =
      pullback.snd (D.baseAtToInitial i hi) (W.ι ≫ D.sourceToBase) ≫ W.ι :=
  pullback.lift_snd _ _ _

/-- The morphism `B_i ×_{B₀} W ⟶ X_i` is the base change of `W ⟶ X₀` along `X_i ⟶ X₀`. -/
theorem restrictSourceAtHom_isPullback (i : I) (hi : D.initial ≤ i) :
    IsPullback (D.restrictSourceAtHom W hW hWci i hi)
      (pullback.snd (D.baseAtToInitial i hi) (W.ι ≫ D.sourceToBase))
      (pullback.snd (D.baseAtToInitial i hi) D.sourceToBase) W.ι :=
  .of_right (by rw [restrictSourceAtHom_fst]; exact .of_hasPullback _ _)
    (restrictSourceAtHom_snd D W hW hWci i hi) (.of_hasPullback _ _)

/-- The morphism `B_i ×_{B₀} W ⟶ X_i` is a closed immersion. -/
theorem isClosedImmersion_restrictSourceAtHom (i : I) (hi : D.initial ≤ i) :
    IsClosedImmersion B S hS (D.restrictSourceAtHom W hW hWci i hi) :=
  (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
    (D.restrictSourceAtHom_isPullback W hW hWci i hi).flip hWci

/-- The base change of `W ⟶ Y₀` to `B_i` is the restriction of `f_i`. -/
theorem restrictSource_mapAt (i : I) (hi : D.initial ≤ i) :
    (D.restrictSource W hW hWci).mapAt i hi =
      D.restrictSourceAtHom W hW hWci i hi ≫ D.mapAt i hi := by
  refine (D.targetAt_isPullback i hi).hom_ext
    (((D.restrictSource W hW hWci).mapAt_fst i hi).trans ?_)
    (((D.restrictSource W hW hWci).mapAt_snd i hi).trans ?_)
  · exact ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (D.mapAt_fst i hi)).trans
      (D.restrictSourceAtHom_fst W hW hWci i hi)).symm
  · exact ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) (D.mapAt_snd i hi)).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ D.map₀)
        (D.restrictSourceAtHom_snd W hW hWci i hi)).trans (Category.assoc _ _ _)).symm

/-! ### The limit -/

/-- The morphism `B ×_{B₀} W ⟶ X`. -/
noncomputable def restrictSourceLimitHom :
    (D.restrictSource W hW hWci).sourceLimit ⟶ D.sourceLimit :=
  pullback.lift (pullback.fst (limit.π D.base (op D.initial)) (W.ι ≫ D.sourceToBase))
    (pullback.snd (limit.π D.base (op D.initial)) (W.ι ≫ D.sourceToBase) ≫ W.ι)
    (pullback.condition.trans (Category.assoc _ _ _).symm)

/-- The morphism `B ×_{B₀} W ⟶ X` commutes with the projections to `B`. -/
theorem restrictSourceLimitHom_fst :
    D.restrictSourceLimitHom W hW hWci ≫
        pullback.fst (limit.π D.base (op D.initial)) D.sourceToBase =
      pullback.fst (limit.π D.base (op D.initial)) (W.ι ≫ D.sourceToBase) :=
  pullback.lift_fst _ _ _

/-- The morphism `B ×_{B₀} W ⟶ X` is over the inclusion `W ⟶ X₀`. -/
theorem restrictSourceLimitHom_snd :
    D.restrictSourceLimitHom W hW hWci ≫
        pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase =
      pullback.snd (limit.π D.base (op D.initial)) (W.ι ≫ D.sourceToBase) ≫ W.ι :=
  pullback.lift_snd _ _ _

/-- The morphism `B ×_{B₀} W ⟶ X` is the base change of `W ⟶ X₀` along `X ⟶ X₀`. -/
theorem restrictSourceLimitHom_isPullback :
    IsPullback (D.restrictSourceLimitHom W hW hWci)
      (pullback.snd (limit.π D.base (op D.initial)) (W.ι ≫ D.sourceToBase))
      (pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase) W.ι :=
  .of_right (by rw [restrictSourceLimitHom_fst]; exact .of_hasPullback _ _)
    (restrictSourceLimitHom_snd D W hW hWci) (.of_hasPullback _ _)

/-- The morphism `B ×_{B₀} W ⟶ X` is a closed immersion. -/
theorem isClosedImmersion_restrictSourceLimitHom :
    IsClosedImmersion B S hS (D.restrictSourceLimitHom W hW hWci) :=
  (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
    (D.restrictSourceLimitHom_isPullback W hW hWci).flip hWci

/-- The base change of `W ⟶ Y₀` to `B` is the restriction of `f`. -/
theorem restrictSource_mapLimit :
    (D.restrictSource W hW hWci).mapLimit =
      D.restrictSourceLimitHom W hW hWci ≫ D.mapLimit := by
  refine D.targetLimit_isPullback.hom_ext
    ((D.restrictSource W hW hWci).mapLimit_fst.trans ?_)
    ((D.restrictSource W hW hWci).mapLimit_snd.trans ?_)
  · exact ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) D.mapLimit_fst).trans
      (D.restrictSourceLimitHom_fst W hW hWci)).symm
  · exact ((Category.assoc _ _ _).trans <| (congrArg (_ ≫ ·) D.mapLimit_snd).trans <|
      (Category.assoc _ _ _).symm.trans <| (congrArg (· ≫ D.map₀)
        (D.restrictSourceLimitHom_snd W hW hWci)).trans (Category.assoc _ _ _)).symm

/-- If `f₀` is locally of finite type, so is `W ⟶ Y₀`. -/
theorem isLocallyOfFiniteType_restrictSource_map₀ (hlft : IsLocallyOfFiniteType B S hS D.map₀) :
    IsLocallyOfFiniteType B S hS (D.restrictSource W hW hWci).map₀ :=
  isLocallyOfFiniteType_comp B S hS hW D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace
    W.ι D.map₀ (isLocallyOfFiniteType_of_isClosedImmersion B S hS W.ι hWci) hlft

end AlgebraicGeometry.Space.MorphismDescentSituation
