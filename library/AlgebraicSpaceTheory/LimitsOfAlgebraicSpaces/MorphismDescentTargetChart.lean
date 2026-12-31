/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DescendingProperties/ClosedImmersionMorphismDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a part of the file, revised.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import Mathlib.LinearAlgebra.Matrix.Rank
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Isomorphism
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDescent
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedRelationSystem
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.StagesReindex
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal

/-!
# Affine charts of the targets in a limit of morphisms

Let `B = lim B_i` be a directed limit of algebraic spaces with affine transition morphisms,
`f₀ : X₀ ⟶ Y₀` a morphism of quasi-compact and quasi-separated algebraic spaces over `B₀`, and
`f_i : X_i ⟶ Y_i` and `f : X ⟶ Y` its base changes to `B_i` and to `B`.  An affine étale chart
`V₀ ⟶ Y₀` gives the affine charts `V_i = B_i ×_{B₀} V₀` of the `Y_i` and their limit
`V = B ×_{B₀} V₀`, a chart of `Y`.  The base change of `f_i` to `V_i` is that of `f₀` along
`V_i ⟶ V₀ ⟶ Y₀`.

## Main definitions

* `AlgebraicGeometry.Space.MorphismDescentSituation.TargetChart`: an affine étale surjective chart
  of `Y₀`.
* `AlgebraicGeometry.Space.MorphismDescentSituation.TargetChart.system`,
  `AlgebraicGeometry.Space.MorphismDescentSituation.TargetChart.bridge`: the `V_i` and `V`.

## Main results

* `AlgebraicGeometry.Space.MorphismDescentSituation.isPullback_mapLimit`
* `AlgebraicGeometry.Space.MorphismDescentSituation.isFiniteType_mapAt`
* `AlgebraicGeometry.Space.MorphismDescentSituation.TargetChart.exists_isPullback_mapAt`: the base
  change of `f_i` to `V_i`.
* `AlgebraicGeometry.Space.MorphismDescentSituation.TargetChart.exists_isPullback_mapLimit`: the
  base change of `f` to `V`.

## References

* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- For a property `P` of schemes that respects isomorphisms, a morphism `w` of the site and a
morphism `h` to its target: the base change of `w` along `h`, formed over the target of `h` in
schemes, has `P` if and only if the one formed in the site has it. -/
theorem prop_overPullback_map_toScheme_iff (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {V W Z : BigFppfOver B S hS} (w : W ⟶ V) (h : Z ⟶ V) :
    P ((Over.pullback ((BigFppfOver.toScheme B S hS).map h)).map
        (Over.homMk ((BigFppfOver.toScheme B S hS).map w) :
          Over.mk ((BigFppfOver.toScheme B S hS).map w) ⟶ Over.mk (𝟙 _))).left ↔
      P ((BigFppfOver.toScheme B S hS).map (pullback.snd w h)) :=
  have : PreservesLimitsOfShape WalkingCospan (BigFppfOver.toScheme B S hS) :=
    comp_preservesLimitsOfShape _ _
  (prop_overPullback_map_left_iff_pullback_snd P _ _).trans
    (prop_snd_iff_of_isPullback P (IsPullback.of_hasPullback _ _)
      ((IsPullback.of_hasPullback w h).map (BigFppfOver.toScheme B S hS)))

namespace MorphismDescentSituation

variable {I : Type u} [Preorder I]
  [IsDirected I (· ≤ ·)] (D : MorphismDescentSituation B S hS I)

/-! ### The base changes of `f₀` -/

/-- The morphism `f` is the base change of `f₀` along `Y ⟶ Y₀`. -/
theorem isPullback_mapLimit :
    IsPullback (pullback.snd (limit.π D.base (op D.initial)) D.sourceToBase) D.mapLimit D.map₀
      (pullback.snd (limit.π D.base (op D.initial)) D.targetToBase) := by
  refine IsPullback.of_bot ?_ D.mapLimit_snd.symm D.targetLimit_isPullback.flip
  convert D.sourceLimit_isPullback.flip using 2
  · exact D.mapLimit_fst
  · exact D.map₀_over

/-- If `f₀` is locally of finite type, so are the `f_i`. -/
theorem isLocallyOfFiniteType_mapAt (hf₀ : IsLocallyOfFiniteType B S hS D.map₀) (i : I)
    (hi : D.initial ≤ i) : IsLocallyOfFiniteType B S hS (D.mapAt i hi) :=
  IsLocallyOfFiniteType.of_isPullback B S hS (D.isPullback_mapAt i hi).flip
    D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace hf₀

/-- If `f₀` is locally of finite type, so is `f`. -/
theorem isLocallyOfFiniteType_mapLimit (hf₀ : IsLocallyOfFiniteType B S hS D.map₀) :
    IsLocallyOfFiniteType B S hS D.mapLimit :=
  IsLocallyOfFiniteType.of_isPullback B S hS D.isPullback_mapLimit.flip
    D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace hf₀

/-- The `X_i` are quasi-compact. -/
theorem isQuasiCompactSpace_sourceAt (i : I) (hi : D.initial ≤ i) :
    IsQuasiCompactSpace B S hS (D.sourceAt i hi) :=
  isQuasiCompactSpace_pullback B S hS _ D.sourceToBase (D.base_isAlgebraicSpace i)
    (D.base_isAlgebraicSpace D.initial) (D.isQuasiCompactSpace_base ⟨i, hi⟩)
    D.source₀_quasiCompact D.base₀_quasiSeparated

/-- The `Y_i` are quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_targetAt (i : I) (hi : D.initial ≤ i) :
    IsAbsolutelyQuasiSeparated B S hS (D.targetAt i hi) :=
  isAbsolutelyQuasiSeparated_pullback B S hS _ D.targetToBase (D.base_isAlgebraicSpace i)
    D.target₀_isAlgebraicSpace (D.base_isAlgebraicSpace D.initial)
    (D.isAbsolutelyQuasiSeparated_base ⟨i, hi⟩) D.target₀_quasiSeparated

/-- If `f₀` is locally of finite type, the `f_i` are of finite type. -/
theorem isFiniteType_mapAt (hf₀ : IsLocallyOfFiniteType B S hS D.map₀) (i : I)
    (hi : D.initial ≤ i) : IsFiniteType B S hS (D.mapAt i hi) :=
  ⟨D.isLocallyOfFiniteType_mapAt hf₀ i hi,
    isQuasiCompact_of_isQuasiCompactSpace B S hS (D.targetAt_isAlgebraicSpace i hi)
      (D.isAbsolutelyQuasiSeparated_targetAt i hi) (D.isQuasiCompactSpace_sourceAt i hi) _⟩

/-! ### Charts of the targets -/

/-- An affine étale surjective chart `V₀ ⟶ Y₀`, for a system `B_i` such that the limits of its
affine charts lie in the site. -/
structure TargetChart where
  /-- The limits of the affine charts of the `B_i` lie in the site. -/
  siteContainsBaseChangeLimits : SiteContainsBaseChangeLimits B S hS D.base
  /-- The affine scheme `V₀`. -/
  obj : BigAffineFppf B S hS
  /-- The chart `V₀ ⟶ Y₀`. -/
  chart : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj obj) ⟶ D.target₀
  /-- The chart is surjective. -/
  chart_surjective : (MorphismProperty.inverseImage
    (@Surjective.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf chart
  /-- The chart is étale. -/
  chart_etale : (MorphismProperty.inverseImage
    (@Etale.{u} : MorphismProperty Scheme.{u})
    (BigFppfOver.toScheme B S hS)).presheaf chart

/-- If the limits of the affine charts of the `B_i` lie in the site, `Y₀` has an affine étale
surjective chart. -/
theorem nonempty_targetChart (hconv : SiteContainsBaseChangeLimits B S hS D.base) :
    Nonempty (TargetChart D) := by
  obtain ⟨U, chart, hU, hsurj, hetale⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS D.target₀
      D.target₀_isAlgebraicSpace).1 D.target₀_quasiCompact
  exact ⟨⟨hconv, ⟨U, hU⟩, chart, hsurj, (isEtale_iff_presheaf_of_yoneda B S hS chart).1 hetale⟩⟩

namespace TargetChart

variable {D} (T : TargetChart D)

/-- The affine schemes `V_i = B_i ×_{B₀} V₀`. -/
noncomputable def system :
    AffineChartSystem B S hS (op D.initial) D.base T.obj (T.chart ≫ D.targetToBase) :=
  affineChartSystem B S hS (op D.initial) D.base T.obj _ (fun {_ _} g ↦ D.transition_affine g)

/-- The limit `V = B ×_{B₀} V₀` of the `V_i`. -/
noncomputable def bridge : AffineChartSystem.LimitBridge T.system :=
  have : Nonempty I := ⟨D.initial⟩
  AffineChartSystem.limitBridgeOfLimitInSite T.system
    (T.system.limitInSite_of_siteContainsBaseChangeLimits T.siteContainsBaseChangeLimits)

/-- The composite `V_i ⟶ V₀ ⟶ Y₀`. -/
noncomputable def toTarget (j : Over (op D.initial)) :
    yoneda.obj (T.system.siteDiagram.obj j) ⟶ D.target₀ :=
  T.system.baseMap j ≫ T.chart

/-- The morphisms `V_i ⟶ Y₀` commute with the transition morphisms. -/
theorem map_comp_toTarget {j k : Over (op D.initial)} (g : j ⟶ k) :
    yoneda.map (T.system.siteDiagram.map g) ≫ T.toTarget k = T.toTarget j := by
  rw [toTarget, toTarget, ← Category.assoc, T.system.baseMap_naturality g]

/-- The chart `V_i ⟶ Y_i` is étale and surjective, and the base change of `f_i` along it is the base
change of `f₀` along `V_i ⟶ Y₀`. -/
theorem exists_isPullback_mapAt (j : Over (op D.initial)) :
    ∃ (c : yoneda.obj (T.system.siteDiagram.obj j) ⟶ D.targetAt j.left.unop (leOfHom j.hom.unop))
      (a : pullback (D.mapAt j.left.unop (leOfHom j.hom.unop)) c ⟶ D.source₀),
      (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c ∧
      (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
        (BigFppfOver.toScheme B S hS)).presheaf c ∧
      IsPullback a (pullback.snd _ c) D.map₀ (T.toTarget j) := by
  have h : IsPullback (T.system.stageMap j) (T.system.baseMap j)
      (D.baseAtToInitial j.left.unop (leOfHom j.hom.unop)) (T.chart ≫ D.targetToBase) :=
    T.system.isPullback j
  obtain ⟨c, hc⟩ : ∃ c, IsPullback c (T.system.baseMap j) _ T.chart :=
    ⟨_, IsPullback.of_right' h (D.targetAt_isPullback j.left.unop (leOfHom j.hom.unop))⟩
  have hp := (IsPullback.of_hasPullback _ c).paste_horiz
    (D.isPullback_mapAt j.left.unop (leOfHom j.hom.unop))
  rw [hc.w] at hp
  exact ⟨c, _, presheaf_of_isPullback B S hS hc.flip T.chart_surjective,
    presheaf_of_isPullback B S hS hc.flip T.chart_etale, hp⟩

/-- The base change of `f` along the chart `V ⟶ Y` is the base change of `f₀` along
`V ⟶ V_i ⟶ Y₀`. -/
theorem exists_isPullback_mapLimit (j : Over (op D.initial)) :
    ∃ (c : yoneda.obj T.bridge.cone.pt ⟶ D.targetLimit)
      (a : pullback D.mapLimit c ⟶ D.source₀),
      IsPullback a (pullback.snd _ c) D.map₀
        (yoneda.map (T.bridge.cone.π.app j) ≫ T.toTarget j) := by
  obtain ⟨c, hc⟩ : ∃ c, IsPullback c T.bridge.toBase _ T.chart :=
    ⟨_, IsPullback.of_right' T.bridge.isPullback D.targetLimit_isPullback⟩
  have hp := (IsPullback.of_hasPullback _ c).paste_horiz D.isPullback_mapLimit
  rw [hc.w, ← T.bridge.baseMap_comp j, Category.assoc] at hp
  exact ⟨c, _, hp⟩

end TargetChart

end MorphismDescentSituation

end AlgebraicGeometry.Space
