/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingMorphismProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphisms
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent.IteratedBaseChange
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatLocusGeometricPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartSquares
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.FiniteType
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.HomologyMap
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.VanishingCohomology
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalNullHomotopy
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.Truncation
public import Preliminaries.CommutativeAlgebra.ColimitPresentation.FinitePresentation
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.StrictlyPerfectApproximation
public import Preliminaries.ModulesOnSites.OverFunctorFree
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Module
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux1
public import SchemeTheory.ConstructionsOfSchemes.LimitDescentGlueing.GlueingAux4
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.Cocycle
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Etale
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Monomorphism
public import SchemeTheory.LimitsOfSchemes.DescendingMorphisms.Surjective
public import SchemeTheory.LimitsOfSchemes.FlatImageSystem
public import SchemeTheory.LimitsOfSchemes.ImageSystemComparison
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.ObjectDescent.Basic
public import SchemeTheory.LimitsOfSchemes.Perfect.Limits
public import SchemeTheory.LimitsOfSchemes.RelativeApproximation.FlatDescent
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.PseudoCoherentTfae
public import SchemeTheory.MorphismsOfSchemes.FinitePresentation.LocallyNoetherian
public import SchemeTheory.MorphismsOfSchemes.Flat.QuasicoherentCriteria
public import SchemeTheory.MorphismsOfSchemes.Flat.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.PseudoCoherentFrom
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic

/-!
# Étale, surjective and universally injective morphisms over a limit

Let `B = lim B_i` be a directed limit of algebraic spaces with affine transition morphisms and
`f₀ : X₀ ⟶ Y₀` a morphism over a stage `B₀`, all quasi-compact and quasi-separated. If `f₀` is
locally of finite presentation and its base change to `B` is étale or surjective, then so is its
base change to some `B_i`; if `f₀` is locally of finite type, the same holds for universally
injective.

## Main results

* `AlgebraicGeometry.Space.MorphismDescentSystem.exists_isEtale_mapAt`: étale morphisms.
* `MorphismDescentSituation.exists_isSurjective_mapAt_of_siteContainsBaseChangeLimits`: surjective
  morphisms.
* `MorphismDescentSituation.exists_universallyInjective_mapAt_of_siteContainsBaseChangeLimits`:
  universally injective morphisms.

## References

* [Stacks Project, Tag 07SL](https://stacks.math.columbia.edu/tag/07SL)
* [Stacks Project, Tag 07SN](https://stacks.math.columbia.edu/tag/07SN)
* [Stacks Project, Tag 084W](https://stacks.math.columbia.edu/tag/084W)
* [Stacks Project, Tag 084X](https://stacks.math.columbia.edu/tag/084X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace CategoryTheory

/-- The base change of `T(V) ×_{T(U)} T(W₀) ⟶ T(W₀)` along `T(W) ⟶ T(W₀)` is the image of
`V ×_U W ⟶ W`, for a functor `T` that preserves fibre products. -/
private theorem prop_iteratedPullback_snd_iff {C : Type*} [Category* C] [HasPullbacks C]
    {A : Type*} [Category* A] [HasPullbacks A] (T : A ⥤ C)
    [PreservesLimitsOfShape WalkingCospan T] (P : MorphismProperty C) [P.RespectsIso]
    {U V W₀ W : A} (r : V ⟶ U) (q₀ : W₀ ⟶ U) (q : W ⟶ U) (t : T.obj W ⟶ T.obj W₀)
    (ht : t ≫ T.map q₀ = T.map q) :
    P (pullback.snd (pullback.snd (T.map r) (T.map q₀)) t) ↔ P (T.map (pullback.snd r q)) := by
  have h := (IsPullback.of_hasPullback (pullback.snd (T.map r) (T.map q₀)) t).paste_horiz
    (IsPullback.of_hasPullback (T.map r) (T.map q₀))
  rw [ht] at h
  exact prop_snd_iff_of_isPullback P h ((IsPullback.of_hasPullback r q).map T)

end CategoryTheory

namespace AlgebraicGeometry.Space

/-! ### Chart squares of a base change -/

section BaseChangeSquares

variable {A : Type*} [Category* A] [HasPullbacks A]

/-- A morphism between base changes that commutes with the projections is the base change. -/
theorem isPullback_of_proj_eq {X Y Bs B' : A} (x : X ⟶ Bs) (y : Y ⟶ Bs) (f : X ⟶ Y)
    (hf : f ≫ y = x) (t : B' ⟶ Bs) (f' : pullback t x ⟶ pullback t y)
    (hf₁ : f' ≫ pullback.fst t y = pullback.fst t x)
    (hf₂ : f' ≫ pullback.snd t y = pullback.snd t x ≫ f) :
    IsPullback (pullback.snd t x) f' f (pullback.snd t y) := by
  refine IsPullback.of_bot ?_ hf₂.symm (IsPullback.of_hasPullback t y).flip
  rw [hf₁, hf]
  exact (IsPullback.of_hasPullback t x).flip

/-- A chart `a` of `X` lifts to a chart of the base change of `X`. -/
private theorem isPullback_chart_baseChange {U X Bs W B' : A} (a : U ⟶ X) (x : X ⟶ Bs)
    (t : B' ⟶ Bs) (p : W ⟶ B') (q : W ⟶ U) (h : IsPullback p q t (a ≫ x)) :
    IsPullback q (pullback.lift (f := t) (g := x) p (q ≫ a)
        (by simpa only [Category.assoc] using h.w)) a (pullback.snd t x) := by
  refine IsPullback.of_bot (t := (IsPullback.of_hasPullback t x).flip) ?_
    (pullback.lift_snd _ _ _).symm
  simpa only [pullback.lift_fst] using h.flip

/-- The base change of a square of charts is a square of charts. -/
private theorem exists_chart_square_baseChange {X Y Bs B' U V W R : A} (x : X ⟶ Bs)
    (y : Y ⟶ Bs) (f : X ⟶ Y) (hf : f ≫ y = x) (t : B' ⟶ Bs) (a : V ⟶ X) (b : U ⟶ Y) (r : V ⟶ U)
    (hr : r ≫ b = a ≫ f) (p : W ⟶ B') (q : W ⟶ U) (hp : IsPullback p q t (b ≫ y))
    {ρ : R ⟶ V} {σ : R ⟶ W} (hσ : IsPullback ρ σ r q)
    (f' : pullback t x ⟶ pullback t y)
    (hf₁ : f' ≫ pullback.fst t y = pullback.fst t x)
    (hf₂ : f' ≫ pullback.snd t y = pullback.snd t x ≫ f) :
    ∃ (a' : R ⟶ pullback t x) (b' : W ⟶ pullback t y),
      IsPullback ρ a' a (pullback.snd t x) ∧
        IsPullback q b' b (pullback.snd t y) ∧ σ ≫ b' = a' ≫ f' := by
  have hbase : r ≫ b ≫ y = a ≫ x := by rw [← Category.assoc, hr, Category.assoc, hf]
  have hp' : IsPullback (σ ≫ p) ρ t (a ≫ x) := by
    simpa only [hbase] using (hσ.paste_vert hp.flip).flip
  refine ⟨_, _, isPullback_chart_baseChange a x t (σ ≫ p) ρ hp',
    isPullback_chart_baseChange b y t p q hp, pullback.hom_ext ?_ ?_⟩
  · simp only [Category.assoc, hf₁, pullback.lift_fst]
  · simp only [Category.assoc, hf₂, pullback.lift_snd, pullback.lift_snd_assoc]
    rw [← Category.assoc, ← hσ.w, Category.assoc, hr]

end BaseChangeSquares

attribute [local instance] MorphismProperty.relative_isStableUnderBaseChange

/-! ### Properties local on étale charts -/

section Transfer

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A property that holds on every square of étale charts of the base change `f'` of `f` holds for
the base change of the morphism of charts `r`. -/
private theorem prop_chartMap_of_holdsOnEveryEtaleChart (P : MorphismProperty Scheme.{u})
    {X Y Bs B' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : X ⟶ Bs) (y : Y ⟶ Bs) (f : X ⟶ Y)
    (hf : f ≫ y = x) (t : B' ⟶ Bs) {U V W : BigFppfOver B S hS}
    (a : yoneda.obj V ⟶ X) (b : yoneda.obj U ⟶ Y) (r : V ⟶ U)
    (hr : yoneda.map r ≫ b = a ≫ f) (ha : representableEtale B S hS a)
    (hb : representableEtale B S hS b)
    (p : yoneda.obj W ⟶ B') (q : W ⟶ U) (hp : IsPullback p (yoneda.map q) t (b ≫ y))
    (f' : pullback t x ⟶ pullback t y)
    (hf₁ : f' ≫ pullback.fst t y = pullback.fst t x)
    (hf₂ : f' ≫ pullback.snd t y = pullback.snd t x ≫ f)
    (hevery : HoldsOnEveryEtaleChart B S hS P f') :
    P ((BigFppfOver.toScheme B S hS).map (pullback.snd r q)) := by
  obtain ⟨a', b', sa, sb, comm⟩ := exists_chart_square_baseChange x y f hf t a b (yoneda.map r)
    hr p (yoneda.map q) hp ((IsPullback.of_hasPullback r q).map yoneda) f' hf₁ hf₂
  exact hevery _ _ a' b' (pullback.snd r q) (MorphismProperty.of_isPullback sa ha)
    (MorphismProperty.of_isPullback sb hb) comm

/-- If the base change of the morphism of charts `r` has a property and the chart `a` is
surjective, the property holds on a surjective square of étale charts of the base change `f'` of
`f`. -/
private theorem holdsOnSurjectiveEtaleChart_of_prop_chartMap (P : MorphismProperty Scheme.{u})
    {X Y Bs B' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : X ⟶ Bs) (y : Y ⟶ Bs) (f : X ⟶ Y)
    (hf : f ≫ y = x) (t : B' ⟶ Bs) {U V W : BigFppfOver B S hS}
    (a : yoneda.obj V ⟶ X) (b : yoneda.obj U ⟶ Y) (r : V ⟶ U)
    (hr : yoneda.map r ≫ b = a ≫ f) (ha : representableEtale B S hS a)
    (hb : representableEtale B S hS b)
    (hs : representableSurjective B S hS a)
    (p : yoneda.obj W ⟶ B') (q : W ⟶ U) (hp : IsPullback p (yoneda.map q) t (b ≫ y))
    (f' : pullback t x ⟶ pullback t y)
    (hf₁ : f' ≫ pullback.fst t y = pullback.fst t x)
    (hf₂ : f' ≫ pullback.snd t y = pullback.snd t x ≫ f)
    (hP : P ((BigFppfOver.toScheme B S hS).map (pullback.snd r q))) :
    HoldsOnSurjectiveEtaleChart B S hS P f' := by
  obtain ⟨a', b', sa, sb, comm⟩ := exists_chart_square_baseChange x y f hf t a b (yoneda.map r)
    hr p (yoneda.map q) hp ((IsPullback.of_hasPullback r q).map yoneda) f' hf₁ hf₂
  exact ⟨_, _, a', b', pullback.snd r q, MorphismProperty.of_isPullback sa ha,
    MorphismProperty.of_isPullback sb hb, MorphismProperty.of_isPullback sa hs, comm, hP⟩

end Transfer

/-! ### Surjectivity on charts -/

section SurjectiveTransfer

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If `f ≫ g` is surjective on points, so is `g`. -/
private theorem isSurjective_of_comp {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : X ⟶ Y}
    {g : Y ⟶ Z} (h : IsSurjective B S hS (f ≫ g)) : IsSurjective B S hS g := by
  refine Function.Surjective.of_comp (g := pointsMap B S hS X f) ?_
  simpa only [← pointsMap_comp] using h

/-- The second projections of two fibre products of the same morphisms are both surjective on
points or both not. -/
private theorem isSurjective_snd_iff {Pb Pb' X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a : Pb ⟶ X} {b : Pb ⟶ Y} {a' : Pb' ⟶ X} {b' : Pb' ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback a b f g) (h' : IsPullback a' b' f g) :
    IsSurjective B S hS b ↔ IsSurjective B S hS b' :=
  ⟨fun hs ↦ isSurjective_of_comp (f := h'.lift a b h.w) (by simpa using hs),
    fun hs ↦ isSurjective_of_comp (f := h.lift a' b' h'.w) (by simpa using hs)⟩

/-- Let `v` be a surjective chart of `Y` and `u` one of `X ×_Y V`. The base change `f'` of `f` is
surjective on points if and only if that of the morphism of charts is. -/
private theorem isSurjective_chart_iff {X Y X' Y' Uu Vv Ww : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {f : X ⟶ Y} {f' : X' ⟶ Y'} {xx : X' ⟶ X} {yy : Y' ⟶ Y}
    {v : Vv ⟶ Y} {v' : Ww ⟶ Y'} {qq : Ww ⟶ Vv} (u : Uu ⟶ pullback f v)
    (hfsq : IsPullback xx f' f yy) (hvsq : IsPullback qq v' v yy)
    (hsu : IsSurjective B S hS u) (hsv : IsSurjective B S hS v) :
    IsSurjective B S hS (pullback.snd (u ≫ pullback.snd f v) qq) ↔ IsSurjective B S hS f' := by
  let a := pullback.snd f v
  let c : pullback (u ≫ a) qq ⟶ pullback a qq :=
    pullback.lift (pullback.fst (u ≫ a) qq ≫ u) (pullback.snd (u ≫ a) qq)
      (by rw [Category.assoc, pullback.condition])
  have hc : IsSurjective B S hS c :=
    surjective_pointsMap_of_isPullback B S hS (isPullback_lift_comp u a qq) hsu
  have hsnd : c ≫ pullback.snd a qq = pullback.snd (u ≫ a) qq := pullback.lift_snd _ _ _
  have heq : IsSurjective B S hS (pullback.snd a qq) ↔
      IsSurjective B S hS (pullback.snd f' v') := by
    have h := (IsPullback.of_hasPullback a qq).paste_horiz (IsPullback.of_hasPullback f v)
    rw [hvsq.w] at h
    exact isSurjective_snd_iff h ((IsPullback.of_hasPullback f' v').paste_horiz hfsq)
  change IsSurjective B S hS (pullback.snd (u ≫ a) qq) ↔ _
  rw [← hsnd]
  constructor
  · intro hs
    have hv' : IsSurjective B S hS v' := surjective_pointsMap_of_isPullback B S hS hvsq hsv
    have h := isSurjective_comp B S hS (heq.mp (isSurjective_of_comp hs)) hv'
    rw [← pullback.condition] at h
    exact isSurjective_of_comp h
  · intro hs
    exact isSurjective_comp B S hS hc (heq.mpr
      (surjective_pointsMap_of_isPullback B S hS (IsPullback.of_hasPullback f' v') hs))

/-- A projection of a fibre product in the site is surjective if and only if that of the presheaves
is so on points. -/
private theorem surjective_map_pullback_snd_iff {Uu Vv Ww : BigFppfOver B S hS}
    (r : Vv ⟶ Uu) (q : Ww ⟶ Uu) :
    Surjective ((BigFppfOver.toScheme B S hS).map (pullback.snd r q)) ↔
      IsSurjective B S hS (pullback.snd (yoneda.map r) (yoneda.map q)) := by
  rw [← AlgebraicGeometry.BigFppfOver.presheaf_inverseImage_yoneda_map_iff B S hS @Surjective.{u}
    (pullback.snd r q),
    presheafSurjective_iff_isSurjective_yoneda B S hS (yoneda.obj Ww)
      (isAlgebraicSpace_yoneda B S hS Ww) (pullback r q) (yoneda.map (pullback.snd r q))]
  exact isSurjective_snd_iff ((IsPullback.of_hasPullback r q).map yoneda)
    (IsPullback.of_hasPullback (yoneda.map r) (yoneda.map q))

end SurjectiveTransfer

/-! ### Squares of affine étale charts -/

section ChartData

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Preorder I] [IsDirected I (· ≤ ·)]

/-- A square of affine étale charts of a morphism descent situation: a surjective chart `V₀ ⟶ Y₀`,
a surjective chart `U₀ ⟶ X₀ ×_{Y₀} V₀` and the morphism `U₀ ⟶ V₀`. -/
private structure ChartSquare (D : MorphismDescentSituation B S hS I) where
  /-- The chart `V₀`. -/
  targetObj : BigAffineFppf B S hS
  /-- The chart `U₀`. -/
  sourceObj : BigAffineFppf B S hS
  /-- The morphism `V₀ ⟶ Y₀`. -/
  targetChart : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj targetObj) ⟶ D.target₀
  /-- The morphism `U₀ ⟶ X₀ ×_{Y₀} V₀`. -/
  cover : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj sourceObj) ⟶
    pullback D.map₀ targetChart
  /-- The morphism `U₀ ⟶ V₀`. -/
  chartMap : (BigAffineFppf.inclusion B S hS).obj sourceObj ⟶
    (BigAffineFppf.inclusion B S hS).obj targetObj
  /-- The chart of the target is étale. -/
  targetChart_etale : representableEtale B S hS targetChart
  /-- The chart of the target is surjective. -/
  targetChart_surjective : representableSurjective B S hS targetChart
  /-- The chart of the fibre product is étale. -/
  cover_etale : representableEtale B S hS cover
  /-- The chart of the fibre product is surjective. -/
  cover_surjective : representableSurjective B S hS cover
  /-- The morphism `U₀ ⟶ V₀` is the second projection of the chart. -/
  yoneda_map_chartMap : yoneda.map chartMap = cover ≫ pullback.snd D.map₀ targetChart

/-- A morphism descent situation has a square of affine étale charts. -/
private theorem nonempty_chartSquare (D : MorphismDescentSituation B S hS I) :
    Nonempty (ChartSquare D) := by
  obtain ⟨U, chart, hU, hchartS, hchartE⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS D.target₀
      D.target₀_isAlgebraicSpace).mp D.target₀_quasiCompact
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj U) := hU
  have hfibSpace : IsAlgebraicSpace B S hS (pullback D.map₀ chart) :=
    isAlgebraicSpace_pullback B S hS D.map₀ chart D.source₀_isAlgebraicSpace
      (isAlgebraicSpace_yoneda B S hS U) D.target₀_isAlgebraicSpace
  have hfib : IsQuasiCompactSpace B S hS (pullback D.map₀ chart) :=
    isQuasiCompactSpace_pullback B S hS D.map₀ chart D.source₀_isAlgebraicSpace
      D.target₀_isAlgebraicSpace D.source₀_quasiCompact
      (isQuasiCompactSpace_yoneda_obj B S hS inferInstance) D.target₀_quasiSeparated
  obtain ⟨V, cover, hV, hcoverS, hcoverE⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS _ hfibSpace).mp hfib
  exact ⟨{ targetObj := ⟨U, hU⟩
           sourceObj := ⟨V, hV⟩
           targetChart := chart
           cover := cover
           chartMap := yoneda.preimage (cover ≫ pullback.snd D.map₀ chart)
           targetChart_etale := (isEtale_iff_presheaf_of_yoneda B S hS chart).mp hchartE
           targetChart_surjective := hchartS
           cover_etale := (isEtale_iff_presheaf_of_yoneda B S hS cover).mp hcoverE
           cover_surjective := hcoverS
           yoneda_map_chartMap := yoneda.map_preimage _ }⟩

/-- The opposite of the index is cofiltered. -/
private theorem isCofiltered_op (D : MorphismDescentSituation B S hS I) : IsCofiltered Iᵒᵖ :=
  have : Nonempty I := ⟨D.initial⟩
  inferInstance

namespace ChartSquare

variable {D : MorphismDescentSituation B S hS I}

/-- The chart `U₀ ⟶ X₀` of the source. -/
private noncomputable def sourceChart (C : ChartSquare D) :
    yoneda.obj ((BigAffineFppf.inclusion B S hS).obj C.sourceObj) ⟶ D.source₀ :=
  C.cover ≫ pullback.fst D.map₀ C.targetChart

private theorem sourceChart_etale (C : ChartSquare D) :
    representableEtale B S hS C.sourceChart := by
  have := isMultiplicative_presheaf_etale B S hS
  exact MorphismProperty.comp_mem _ _ _ C.cover_etale
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback D.map₀ C.targetChart).flip
      C.targetChart_etale)

private theorem sourceChart_surjective (C : ChartSquare D) :
    representableSurjective B S hS C.sourceChart := by
  have := isMultiplicative_presheaf_surjective B S hS
  exact MorphismProperty.comp_mem _ _ _ C.cover_surjective
    (MorphismProperty.of_isPullback (IsPullback.of_hasPullback D.map₀ C.targetChart).flip
      C.targetChart_surjective)

private theorem yoneda_map_chartMap_comp_targetChart (C : ChartSquare D) :
    yoneda.map C.chartMap ≫ C.targetChart = C.sourceChart ≫ D.map₀ := by
  rw [C.yoneda_map_chartMap]
  simp only [sourceChart, Category.assoc, pullback.condition]

/-- The morphism `V₀ ⟶ B₀`. -/
private noncomputable def baseChart (C : ChartSquare D) :
    yoneda.obj ((BigAffineFppf.inclusion B S hS).obj C.targetObj) ⟶ D.base.obj (op D.initial) :=
  C.targetChart ≫ D.targetToBase

/-- The system of the base changes of `V₀` to the stages. -/
private noncomputable def system (C : ChartSquare D) :
    AffineChartSystem B S hS (op D.initial) D.base C.targetObj C.baseChart :=
  affineChartSystem B S hS (op D.initial) D.base C.targetObj C.baseChart
    (fun {_ _} g ↦ D.transition_affine g)

/-- The limit of the system of charts. -/
private noncomputable def bridge (C : ChartSquare D)
    (hconv : SiteContainsBaseChangeLimits B S hS D.base) :
    AffineChartSystem.LimitBridge C.system := by
  have := isCofiltered_op D
  exact AffineChartSystem.limitBridgeOfLimitInSite C.system
    (C.system.limitInSite_of_siteContainsBaseChangeLimits hconv)

/-- The system of charts as schemes. -/
private noncomputable abbrev diagram (C : ChartSquare D) : Over (op D.initial) ⥤ Scheme.{u} :=
  C.system.schemeDiagram

/-- The limit of the system of charts as schemes. -/
private noncomputable abbrev cone (C : ChartSquare D)
    (hconv : SiteContainsBaseChangeLimits B S hS D.base) :
    Cone C.diagram :=
  (BigFppfOver.toScheme B S hS).mapCone (C.bridge hconv).cone

/-- It is a limit. -/
private noncomputable def isLimitCone (C : ChartSquare D)
    (hconv : SiteContainsBaseChangeLimits B S hS D.base) : IsLimit (C.cone hconv) :=
  (C.bridge hconv).schemeIsLimit

private theorem isPullback_toChart (C : ChartSquare D)
    (j : Over (op D.initial)) :
    IsPullback (C.system.stageMap j) (yoneda.map (C.system.toChart j))
      (D.baseAtToInitial j.left.unop (leOfHom j.hom.unop)) C.baseChart := by
  rw [AffineChartSystem.yoneda_map_toChart,
    show D.baseAtToInitial j.left.unop (leOfHom j.hom.unop) = D.base.map j.hom from
      congrArg D.base.map (Subsingleton.elim _ _)]
  exact C.system.isPullback j

private theorem isPullback_bridge_toChart (C : ChartSquare D)
    (hconv : SiteContainsBaseChangeLimits B S hS D.base) :
    IsPullback (C.bridge hconv).toLimit (yoneda.map (C.bridge hconv).toChart)
      (limit.π D.base (op D.initial)) C.baseChart := by
  rw [AffineChartSystem.LimitBridge.yoneda_map_toChart]
  exact (C.bridge hconv).isPullback

private theorem toScheme_cone_π_comp_toChart (C : ChartSquare D)
    (hconv : SiteContainsBaseChangeLimits B S hS D.base)
    (j : Over (op D.initial)) :
    (C.cone hconv).π.app j ≫ (BigFppfOver.toScheme B S hS).map (C.system.toChart j) =
      (BigFppfOver.toScheme B S hS).map (C.bridge hconv).toChart := by
  change (BigFppfOver.toScheme B S hS).map ((C.bridge hconv).cone.π.app j) ≫ _ = _
  rw [← Functor.map_comp, (C.bridge hconv).π_comp_toChart j]

private theorem toScheme_diagram_map_comp_toChart (C : ChartSquare D)
    {j k : Over (op D.initial)} (g : j ⟶ k) :
    C.diagram.map g ≫ (BigFppfOver.toScheme B S hS).map (C.system.toChart k) =
      (BigFppfOver.toScheme B S hS).map (C.system.toChart j) := by
  change (BigFppfOver.toScheme B S hS).map (C.system.siteDiagram.map g) ≫ _ = _
  rw [← Functor.map_comp, C.system.map_comp_toChart g]

/-- The base change of `U₀ ⟶ V₀` to a chart is affine. -/
private theorem isAffine_pullback_chartMap_toChart (C : ChartSquare D) (j : Over (op D.initial)) :
    IsAffine (pullback ((BigFppfOver.toScheme B S hS).map C.chartMap)
      ((BigFppfOver.toScheme B S hS).map (C.system.toChart j))) := by
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj (C.system.siteDiagram.obj j)) :=
    C.system.isAffine_obj j
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((BigAffineFppf.inclusion B S hS).obj C.targetObj)) := C.targetObj.property
  have : IsAffine ((BigFppfOver.toScheme B S hS).obj
      ((BigAffineFppf.inclusion B S hS).obj C.sourceObj)) := C.sourceObj.property
  have : _root_.AlgebraicGeometry.IsAffineHom
      ((BigFppfOver.toScheme B S hS).map (C.system.toChart j)) := isAffineHom_of_isAffine _
  exact isAffine_of_isAffineHom (pullback.fst ((BigFppfOver.toScheme B S hS).map C.chartMap)
    ((BigFppfOver.toScheme B S hS).map (C.system.toChart j)))

/-- The system of charts is cofiltered, with affine transition morphisms, and its schemes are
quasi-compact and quasi-separated. -/
private theorem stage_instances (C : ChartSquare D) :
    IsCofiltered (Over (op D.initial)) ∧
      (∀ {j k : Over (op D.initial)} (g : j ⟶ k),
        _root_.AlgebraicGeometry.IsAffineHom (C.diagram.map g)) ∧
      (∀ j, CompactSpace (C.diagram.obj j)) ∧ ∀ j, QuasiSeparatedSpace (C.diagram.obj j) := by
  have := isCofiltered_op D
  exact ⟨inferInstance, fun g ↦ C.system.isAffineHom_map g,
    fun j ↦ have := C.system.isAffine_obj j; Scheme.compactSpace_of_isAffine _,
    fun j ↦ have := C.system.isAffine_obj j; inferInstance⟩

private theorem locallyOfFinitePresentation_chartMap (C : ChartSquare D)
    (fp : IsLocallyOfFinitePresentation B S hS D.map₀) :
    LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map C.chartMap) :=
  fp _ _ C.sourceChart C.targetChart C.chartMap C.sourceChart_etale C.targetChart_etale
    C.yoneda_map_chartMap_comp_targetChart

/-- A property `Q` of morphisms of algebraic spaces that is a property `P` of the squares of étale
charts is, for a base change of `f₀`, the property `P` of the base change of `U₀ ⟶ V₀`. -/
private theorem prop_iff_prop_chartMap (C : ChartSquare D) (P : MorphismProperty Scheme.{u})
    (Q : ∀ {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, (F ⟶ G) → Prop)
    (hQ : ∀ {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, IsAlgebraicSpace B S hS F →
      IsAlgebraicSpace B S hS G → ∀ f : F ⟶ G, Q f → HoldsOnEveryEtaleChart B S hS P f)
    (hQ' : ∀ {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, IsAlgebraicSpace B S hS F →
      IsAlgebraicSpace B S hS G → ∀ f : F ⟶ G, HoldsOnSurjectiveEtaleChart B S hS P f → Q f)
    (B' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (t : B' ⟶ D.base.obj (op D.initial))
    (W : BigFppfOver B S hS) (p : yoneda.obj W ⟶ B')
    (q : W ⟶ (BigAffineFppf.inclusion B S hS).obj C.targetObj)
    (hp : IsPullback p (yoneda.map q) t C.baseChart)
    (f' : pullback t D.sourceToBase ⟶ pullback t D.targetToBase)
    (hf₁ : f' ≫ pullback.fst t D.targetToBase = pullback.fst t D.sourceToBase)
    (hf₂ : f' ≫ pullback.snd t D.targetToBase = pullback.snd t D.sourceToBase ≫ D.map₀)
    (hX : IsAlgebraicSpace B S hS (pullback t D.sourceToBase))
    (hY : IsAlgebraicSpace B S hS (pullback t D.targetToBase)) :
    Q f' ↔ P ((BigFppfOver.toScheme B S hS).map (pullback.snd C.chartMap q)) :=
  ⟨fun h ↦ prop_chartMap_of_holdsOnEveryEtaleChart _ D.sourceToBase D.targetToBase D.map₀
    D.map₀_over t C.sourceChart C.targetChart C.chartMap C.yoneda_map_chartMap_comp_targetChart
    C.sourceChart_etale C.targetChart_etale p q hp f' hf₁ hf₂ (hQ hX hY f' h), fun h ↦ hQ' hX hY f'
    (holdsOnSurjectiveEtaleChart_of_prop_chartMap _ D.sourceToBase D.targetToBase D.map₀
      D.map₀_over t C.sourceChart C.targetChart C.chartMap C.yoneda_map_chartMap_comp_targetChart
      C.sourceChart_etale C.targetChart_etale C.sourceChart_surjective p q hp f' hf₁ hf₂ h)⟩

end ChartSquare

/-! ### Descending a property of the morphism along the limit -/

/-- Let `Q` be a property of morphisms of algebraic spaces that is, for the base changes of `f₀`, a
property `P` of the base change of the morphism of charts `U₀ ⟶ V₀`, and let `P` descend from a
limit of affine schemes to a stage for morphisms with a property `R` stable under base change. If
`U₀ ⟶ V₀` has `R` and the base change of `f₀` to the limit has `Q`, then so has the base change to
some stage. -/
private theorem exists_prop_mapAt_of_prop_mapLimit {D : MorphismDescentSituation B S hS I}
    (C : ChartSquare D) (hconv : SiteContainsBaseChangeLimits B S hS D.base)
    (Q : ∀ {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}, (F ⟶ G) → Prop)
    (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    (R : MorphismProperty Scheme.{u}) [R.IsStableUnderBaseChange]
    (hR : R ((BigFppfOver.toScheme B S hS).map C.chartMap))
    (htransfer : ∀ (B' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
      (t : B' ⟶ D.base.obj (op D.initial)) (W : BigFppfOver B S hS) (p : yoneda.obj W ⟶ B')
      (q : W ⟶ (BigAffineFppf.inclusion B S hS).obj C.targetObj),
      IsPullback p (yoneda.map q) t C.baseChart →
      ∀ f' : pullback t D.sourceToBase ⟶ pullback t D.targetToBase,
        f' ≫ pullback.fst t D.targetToBase = pullback.fst t D.sourceToBase →
        f' ≫ pullback.snd t D.targetToBase = pullback.snd t D.sourceToBase ≫ D.map₀ →
        IsAlgebraicSpace B S hS (pullback t D.sourceToBase) →
        IsAlgebraicSpace B S hS (pullback t D.targetToBase) →
        (Q f' ↔ P ((BigFppfOver.toScheme B S hS).map (pullback.snd C.chartMap q))))
    (hdescend : ∀ (j₀ : Over (op D.initial)) (X₀ Y₀ : Over (C.diagram.obj j₀)) (f₀ : X₀ ⟶ Y₀),
      CompactSpace X₀.left → QuasiSeparatedSpace X₀.left → CompactSpace Y₀.left →
      QuasiSeparatedSpace Y₀.left → R f₀.left →
      P ((Over.pullback ((C.cone hconv).π.app j₀)).map f₀).left →
      ∃ (j : Over (op D.initial)) (g : j ⟶ j₀),
        P ((Over.pullback (C.diagram.map g)).map f₀).left)
    (hlimit : Q D.mapLimit) :
    ∃ (i : I) (hi : D.initial ≤ i), Q (D.mapAt i hi) := by
  let j₀ : Over (op D.initial) := Over.mk (𝟙 (op D.initial))
  let T := BigFppfOver.toScheme B S hS
  let fbase := pullback.snd (T.map C.chartMap) (T.map (C.system.toChart j₀))
  let X₀ : Over (C.diagram.obj j₀) := Over.mk fbase
  let Y₀ : Over (C.diagram.obj j₀) := Over.mk (𝟙 (C.diagram.obj j₀))
  have hX₀aff : IsAffine X₀.left := C.isAffine_pullback_chartMap_toChart j₀
  have hY₀aff : IsAffine Y₀.left := C.system.isAffine_obj j₀
  have hf₀R : R (Over.homMk fbase : X₀ ⟶ Y₀).left :=
    MorphismProperty.of_isPullback
      (IsPullback.of_hasPullback (T.map C.chartMap) (T.map (C.system.toChart j₀))) hR
  have hover : P ((Over.pullback ((C.cone hconv).π.app j₀)).map
      (Over.homMk fbase : X₀ ⟶ Y₀)).left := by
    refine (prop_overPullback_map_left_iff_pullback_snd P fbase ((C.cone hconv).π.app j₀)).mpr <|
      (prop_iteratedPullback_snd_iff (BigFppfOver.toScheme B S hS) P C.chartMap
        (C.system.toChart j₀) (C.bridge hconv).toChart ((C.cone hconv).π.app j₀)
        (C.toScheme_cone_π_comp_toChart hconv j₀)).mpr ?_
    exact (htransfer _ _ _ (C.bridge hconv).toLimit (C.bridge hconv).toChart
      (C.isPullback_bridge_toChart hconv) D.mapLimit D.mapLimit_fst D.mapLimit_snd
      D.sourceLimit_isAlgebraicSpace D.targetLimit_isAlgebraicSpace).mp hlimit
  obtain ⟨j, g, hstage⟩ := hdescend j₀ X₀ Y₀ (Over.homMk fbase)
    (Scheme.compactSpace_of_isAffine _) inferInstance (Scheme.compactSpace_of_isAffine _)
    inferInstance hf₀R hover
  refine ⟨j.left.unop, leOfHom j.hom.unop, (htransfer _ _ _ (C.system.stageMap j)
    (C.system.toChart j) (C.isPullback_toChart j) (D.mapAt _ _) (D.mapAt_fst _ _)
    (D.mapAt_snd _ _) (D.sourceAt_isAlgebraicSpace _ _)
    (D.targetAt_isAlgebraicSpace _ _)).mpr ?_⟩
  exact (prop_iteratedPullback_snd_iff (BigFppfOver.toScheme B S hS) P C.chartMap
    (C.system.toChart j₀) (C.system.toChart j) (C.diagram.map g)
    (C.toScheme_diagram_map_comp_toChart g)).mp
    ((prop_overPullback_map_left_iff_pullback_snd P fbase (C.diagram.map g)).mp hstage)

namespace MorphismDescentSituation

/-- If `f₀` is locally of finite presentation and its base change to the limit is étale, then so is
its base change to some stage. -/
theorem exists_isEtale_mapAt_of_siteContainsBaseChangeLimits
    (D : MorphismDescentSituation B S hS I) (hconv : SiteContainsBaseChangeLimits B S hS D.base)
    (etale : IsEtale B S hS D.mapLimit) (fp : IsLocallyOfFinitePresentation B S hS D.map₀) :
    ∃ (i : I) (le : D.initial ≤ i), IsEtale B S hS (D.mapAt i le) := by
  obtain ⟨C⟩ := nonempty_chartSquare D
  refine exists_prop_mapAt_of_prop_mapLimit C hconv (fun {_ _} f ↦ IsEtale B S hS f)
    (@AlgebraicGeometry.Etale.{u}) (@LocallyOfFinitePresentation)
    (C.locallyOfFinitePresentation_chartMap fp)
    (C.prop_iff_prop_chartMap _ _
      (fun hX hY f' h ↦ (isEtale_iff_holdsOnEveryEtaleChart B S hS hX hY f').mp h)
      fun hX hY f' ⟨_, _, _, _, _, ha, hb, hs, hab, hP⟩ ↦
        (isEtale_iff_exists_etale_chart_square B S hS hX hY f').mpr
          ⟨_, _, _, _, _, hab.symm, hs, ha, hb, hP⟩) ?_ etale
  · intro j₀ X₀ Y₀ f₀ h₁ h₂ h₃ h₄ h₅ h₆
    obtain ⟨_, _, _, _⟩ := C.stage_instances
    obtain ⟨jj, hjj⟩ :=
      exists_etale_pullback_of_isLimit C.diagram (C.cone hconv) (C.isLimitCone hconv) j₀ X₀ Y₀ f₀
    exact ⟨jj.left, jj.hom, hjj⟩

/-- If `f₀` is locally of finite presentation and its base change to the limit is surjective, then
so is its base change to some stage. -/
theorem exists_isSurjective_mapAt_of_siteContainsBaseChangeLimits
    (D : MorphismDescentSituation B S hS I) (hconv : SiteContainsBaseChangeLimits B S hS D.base)
    (surjective : IsSurjective B S hS D.mapLimit)
    (fp : IsLocallyOfFinitePresentation B S hS D.map₀) :
    ∃ (i : I) (le : D.initial ≤ i), IsSurjective B S hS (D.mapAt i le) := by
  obtain ⟨C⟩ := nonempty_chartSquare D
  have hcover : IsSurjective B S hS C.cover :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS _
      (isAlgebraicSpace_pullback B S hS D.map₀ C.targetChart D.source₀_isAlgebraicSpace
        (isAlgebraicSpace_yoneda B S hS _) D.target₀_isAlgebraicSpace) _ C.cover).mp
      C.cover_surjective
  have hchart : IsSurjective B S hS C.targetChart :=
    (presheafSurjective_iff_isSurjective_yoneda B S hS _ D.target₀_isAlgebraicSpace _
      C.targetChart).mp C.targetChart_surjective
  refine exists_prop_mapAt_of_prop_mapLimit C hconv (fun {_ _} f ↦ IsSurjective B S hS f)
    (@Surjective.{u}) (@LocallyOfFinitePresentation)
    (C.locallyOfFinitePresentation_chartMap fp) ?_ ?_ surjective
  · intro B' t W p q hp f' hf₁ hf₂ _ _
    rw [surjective_map_pullback_snd_iff, C.yoneda_map_chartMap]
    exact (isSurjective_chart_iff C.cover
      (isPullback_of_proj_eq D.sourceToBase D.targetToBase D.map₀ D.map₀_over t f' hf₁ hf₂)
      (isPullback_chart_baseChange C.targetChart D.targetToBase t p (yoneda.map q) hp)
      hcover hchart).symm
  · intro j₀ X₀ Y₀ f₀ h₁ h₂ h₃ h₄ h₅ h₆
    obtain ⟨_, _, _, _⟩ := C.stage_instances
    exact exists_surjective_baseChange_of_surjective_limitBaseChange C.diagram (C.cone hconv)
      (C.isLimitCone hconv) j₀ X₀ Y₀ f₀

/-- The situation of the diagonal `X₀ ⟶ X₀ ×_{Y₀} X₀`. -/
private noncomputable def diagonal (D : MorphismDescentSituation B S hS I) :
    MorphismDescentSituation B S hS I :=
  { D with
    target₀ := pullback D.map₀ D.map₀
    targetToBase := pullback.fst D.map₀ D.map₀ ≫ D.sourceToBase
    map₀ := pullback.diagonal D.map₀
    map₀_over := by rw [pullback.diagonal_fst_assoc]
    target₀_isAlgebraicSpace :=
      isAlgebraicSpace_pullback B S hS D.map₀ D.map₀ D.source₀_isAlgebraicSpace
        D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace
    target₀_quasiCompact :=
      isQuasiCompactSpace_pullback B S hS D.map₀ D.map₀ D.source₀_isAlgebraicSpace
        D.target₀_isAlgebraicSpace D.source₀_quasiCompact D.source₀_quasiCompact
        D.target₀_quasiSeparated
    target₀_quasiSeparated :=
      isAbsolutelyQuasiSeparated_pullback B S hS D.map₀ D.map₀
        D.source₀_isAlgebraicSpace D.source₀_isAlgebraicSpace D.target₀_isAlgebraicSpace
        D.source₀_quasiSeparated D.source₀_quasiSeparated }

/-- If `f₀` is locally of finite type and its base change to the limit is universally injective,
then so is its base change to some stage. -/
@[stacks 084X "under the site convention"]
theorem exists_universallyInjective_mapAt_of_siteContainsBaseChangeLimits
    (D : MorphismDescentSituation B S hS I)
    (hconv : SiteContainsBaseChangeLimits B S hS D.base)
    (injective : UniversallyInjective B S hS D.mapLimit)
    (ft : IsLocallyOfFiniteType B S hS D.map₀) :
    ∃ (i : I) (le : D.initial ≤ i), UniversallyInjective B S hS (D.mapAt i le) := by
  have hdiag₀ : IsLocallyOfFinitePresentation B S hS D.diagonal.map₀ :=
    isLocallyOfFinitePresentation_pullbackDiagonal B S hS D.map₀ D.source₀_isAlgebraicSpace
      D.target₀_isAlgebraicSpace ft
  have hdiagLim : IsSurjective B S hS D.diagonal.mapLimit :=
    (isSurjective_baseChange_diagonal_iff B S hS D.sourceToBase D.targetToBase
      (limit.π D.base (op D.initial)) D.map₀ D.map₀_over D.mapLimit D.mapLimit_fst
      D.mapLimit_snd).mpr
      (isSurjective_diagonal_of_universallyInjective B S hS D.sourceLimit_isAlgebraicSpace
        D.mapLimit injective)
  obtain ⟨i, hi, hsurj⟩ := exists_isSurjective_mapAt_of_siteContainsBaseChangeLimits D.diagonal
    hconv hdiagLim hdiag₀
  refine ⟨i, hi, universallyInjective_of_isSurjective_diagonal B S hS (D.mapAt i hi)
    ((isSurjective_baseChange_diagonal_iff B S hS D.sourceToBase D.targetToBase
    (D.baseAtToInitial i hi) D.map₀ D.map₀_over (D.mapAt i hi) (D.mapAt_fst i hi)
    (D.mapAt_snd i hi)).mp hsurj)⟩

end MorphismDescentSituation

/-- If `f₀` is locally of finite presentation and its base change to the limit is étale, then so is
its base change to some stage. -/
@[stacks 07SL, ega "IV 17.7.8" "(ii) étale"]
theorem MorphismDescentSystem.exists_isEtale_mapAt (D : MorphismDescentSystem B S hS I)
    (etale : IsEtale B S hS D.mapLimit) (fp : IsLocallyOfFinitePresentation B S hS D.map₀) :
    ∃ (i : I) (le : D.initial ≤ i), IsEtale B S hS (D.mapAt i le) :=
  have : Nonempty I := ⟨D.initial⟩
  D.exists_isEtale_mapAt_of_siteContainsBaseChangeLimits
    (IsSiteSmall.siteContainsBaseChangeLimits B S hS D.base (IsSiteSmall.of_lt_cof_op D.indexSize))
    etale fp

end ChartData

end AlgebraicGeometry.Space
