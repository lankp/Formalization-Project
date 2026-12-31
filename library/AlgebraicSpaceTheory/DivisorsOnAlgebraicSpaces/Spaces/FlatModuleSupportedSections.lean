/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleSupportedSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformLocalGenerators
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.StrictTransformUniversalProperty
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.FlatLocusGeometricPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EffectiveCartierChartPairs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartZariskiStalkGermVanishing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
import Preliminaries.CommutativeAlgebra.Flat.ClosedSubset.DirectedColimit
import Preliminaries.MoreOnAlgebra.Flat.ClosedSubset.FlatAlongZeroLocus
import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence

/-!
# Sections of a flat module supported on the inverse image of a Cartier divisor

Let `f : Y ⟶ X` be a morphism of algebraic spaces and `D ⊆ X` a closed subspace whose inverse images
on the étale charts of `X` are effective Cartier divisors.  A quasi-coherent `𝒪_Y`-module that is
flat over `X` at the geometric points over `D` has no sections supported on `f⁻¹(D)`.  For the
projection `X ×_A A' ⟶ A'` of a blowup `A' ⟶ A` and the pullback of a module on `X`, this is Stacks
0865, part (2).

## Main results

* `AlgebraicGeometry.Space.hasNoSectionsSupportedIn_preimage_of_isFlatOverAtGeometricPoint`: there
  are no sections supported on `f⁻¹(D)`. *
  `supportedSections_exceptionalPreimage_ι_eq_zero_of_isFlatOverAtGeometricPoint`:
  the case of a blowup.

## References

* [Stacks Project, Tag 0859](https://stacks.math.columbia.edu/tag/0859)
* [Stacks Project, Tag 0862](https://stacks.math.columbia.edu/tag/0862)
* [Stacks Project, Tag 0865](https://stacks.math.columbia.edu/tag/0865)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VW](https://stacks.math.columbia.edu/tag/05VW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### Ideal-power torsion of a module at a principal ideal -/

/-- Let `h : V₀ ⟶ U₀` be a morphism to an affine scheme, `a` a nonzerodivisor on `U₀`, and `M` a
module over the local ring of `V₀` at `y`.  If the germ of the pullback of `a` at `y` is a unit or
`M` is flat over the local ring of `U₀` at `h y`, then an element of `M` annihilated by a power of
that germ is zero. -/
private theorem eq_zero_of_pow_smul_eq_zero_of_flat {V₀ U₀ : Scheme.{u}} [IsAffine U₀]
    (h : V₀ ⟶ U₀) {a : Γ(U₀, ⊤)} (ha : IsSMulRegular Γ(U₀, ⊤) a) (y : V₀)
    (M : Type*) [AddCommGroup M] [Module ↥(V₀.presheaf.stalk y) M] (z : M) (n : ℕ)
    (hz : V₀.presheaf.germ ⊤ y trivial (h.appTop a ^ n) • z = 0)
    (hflat : ¬ IsUnit (V₀.presheaf.germ ⊤ y trivial (h.appTop a)) →
      letI : Module ↥(U₀.presheaf.stalk (h.base y)) M :=
        Module.compHom _ (h.stalkMap y).hom
      Module.Flat ↥(U₀.presheaf.stalk (h.base y)) M) :
    z = 0 := by
  rw [map_pow] at hz
  by_cases hu : IsUnit (V₀.presheaf.germ ⊤ y trivial (h.appTop a))
  · exact ((hu.pow n).smul_eq_zero).mp hz
  · let : Module ↥(U₀.presheaf.stalk (h.base y)) M := Module.compHom _ (h.stalkMap y).hom
    have : Module.Flat ↥(U₀.presheaf.stalk (h.base y)) M := hflat hu
    set aR : U₀.presheaf.stalk (h.base y) :=
      U₀.presheaf.germ ⊤ (h.base y) trivial a with haR
    have hregR : IsSMulRegular (U₀.presheaf.stalk (h.base y)) aR :=
      isSMulRegular_germ_of_isAffineOpen U₀ (isAffineOpen_top U₀) ha ⟨h.base y, trivial⟩
    have hnzd : ∀ {R : Type u} [CommRing R] {c : R},
        IsSMulRegular R c → c ∈ nonZeroDivisors R := fun hc ↦
      mem_nonZeroDivisors_iff.mpr
        ⟨fun x hx ↦ hc (by simpa [smul_eq_mul] using hx),
          fun x hx ↦ hc (by simpa [smul_eq_mul, mul_comm] using hx)⟩
    have hscalar : V₀.presheaf.germ ⊤ y trivial (h.appTop a) = (h.stalkMap y).hom aR :=
      (Scheme.Hom.germ_stalkMap_apply h ⊤ y trivial a).symm
    have hsmulR : ∀ x : M, aR ^ n • x = (h.stalkMap y).hom (aR ^ n) • x := fun _ ↦ rfl
    have key : aR ^ n • z = aR ^ n • (0 : M) := by
      rwa [smul_zero, hsmulR, map_pow, ← hscalar]
    exact Module.Flat.isSMulRegular_of_nonZeroDivisors (pow_mem (hnzd hregR) n) key

/-! ### Flatness at a geometric point read on the Zariski stalk of a chart -/

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- If `G` is flat over `X` at a geometric point of `Y`, then the Zariski stalk of `G` on a chart of
`Y` is flat over the local ring of a chart of `X`. -/
private theorem flat_chartZariskiModuleStalk_of_isFlatOverAtGeometricPoint
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (G : Modules.{u, u} B S hS Y.1 Y.2)
    [G.IsQuasicoherentOnSite] {ybar : GeometricPoint B S hS Y.1}
    (N : SmallEtaleNeighborhood ybar) (W : SmallEtale B S hS X.1)
    (g : (SmallEtale.toOver B S hS Y.1).obj N.chart ⟶ (SmallEtale.toOver B S hS X.1).obj W)
    (hcomm : N.chart.obj.hom ≫ f.hom = yoneda.map g ≫ W.obj.hom)
    (hF : IsFlatOverAtGeometricPoint B S hS f G ybar) :
    letI : Module ↥((chartScheme W).presheaf.stalk
        (((BigFppfOver.toScheme B S hS).map g).base (chartPoint B S hS Y.1 N)))
        ↥(chartZariskiModuleStalk B S hS Y.1 Y.2 N G) :=
      Module.compHom _ (((BigFppfOver.toScheme B S hS).map g).stalkMap
        (chartPoint B S hS Y.1 N)).hom
    Module.Flat ↥((chartScheme W).presheaf.stalk
        (((BigFppfOver.toScheme B S hS).map g).base (chartPoint B S hS Y.1 N)))
      ↥(chartZariskiModuleStalk B S hS Y.1 Y.2 N G) :=
  (isFlatOverAtOnChartDiagram_iff_flat_chartZariskiModuleStalk B S hS Y.2 G N W g hcomm).mp
    ((isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS f G N W g hcomm).mpr hF)

/-! ### No sections supported on the inverse image -/

/-- Let `N` be an affine étale chart of `Y` around a geometric point `ybar`, on which the ideal of
`f⁻¹(D)` is generated by `c`.  If the germ of `c` is not a unit, then `ybar` lies over `D`. -/
private theorem pointsMap_mem_range_of_not_isUnit_germ {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (D : ClosedSubspaces B S hS X.1) {ybar : GeometricPoint B S hS Y.1}
    (N : SmallEtaleNeighborhood ybar) (hN : IsAffine (chartScheme N.chart))
    (c : chartRing B S hS Y.1 Y.2 N.chart)
    (hgen : definingIdealAt B S hS Y (preimageClosedSubspace f D) (op N.chart) = Ideal.span {c})
    (hc : ¬ IsUnit ((chartScheme N.chart).presheaf.germ ⊤ (chartPoint B S hS Y.1 N) trivial c)) :
    pointsMap B S hS Y.1 f.hom ybar.image ∈
      Set.range (pointsMap B S hS D.1.toFunctor D.1.ι) := by
  have hpt : chartPoint B S hS Y.1 N ∈ chartPointsMap N.chart ⁻¹'
      Set.range (pointsMap B S hS (preimageClosedSubspace f D).1.toFunctor
        (preimageClosedSubspace f D).1.ι) := by
    rw [preimage_chartPointsMap_range_ι_eq_zeroLocus B S hS Y _ N.chart hN _ hgen]
    refine (Scheme.mem_zeroLocus_iff _ _ _).mpr ?_
    rintro z hz
    obtain ⟨d, rfl⟩ := Ideal.mem_span_singleton.mp hz
    exact fun h ↦ hc ((Scheme.mem_basicOpen (chartScheme N.chart) (U := ⊤) _ _ trivial).mp
      ((Scheme.basicOpen_mul (chartScheme N.chart) c d).le h).1)
  rw [← (chartPoint_iff_pointOfEtaleChart_eq B S hS N.chart (chartPoint B S hS Y.1 N)
    ybar.image).mp (chartPoint_isChartPoint B S hS ybar N)]
  exact (range_pointsMap_preimage_ι B S hS f.hom D.1).le hpt

/-- Let `N` be an affine étale chart of `Y` around a geometric point `ybar` over an affine étale
chart `U` of `X`, such that the ideal of `f⁻¹(D)` on `N` is generated by the pullback `c` of a
nonzerodivisor `a` on `U`.  Let `G` be flat over `X` at `ybar` if `ybar` lies over `D`.  Then the
germ at `ybar` of a section of `G` over `N` annihilated by a power of `c` is zero. -/
private theorem germ_eq_zero_of_pow_smul_eq_zero {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (D : ClosedSubspaces B S hS X.1) (G : Modules.{u, u} B S hS Y.1 Y.2)
    (hG : G.IsQuasicoherentOnSite) {ybar : GeometricPoint B S hS Y.1}
    (N : SmallEtaleNeighborhood ybar) (hN : IsAffine (chartScheme N.chart))
    (U : SmallEtale B S hS X.1) (hU : IsAffine (chartScheme U))
    (p : N.chart.1.left ⟶ U.1.left) (hp : yoneda.map p ≫ U.1.hom = N.chart.1.hom ≫ f.hom)
    {a : Γ(chartScheme U, ⊤)} (ha : IsSMulRegular Γ(chartScheme U, ⊤) a)
    {c : chartRing B S hS Y.1 Y.2 N.chart}
    (hc : ((BigFppfOver.toScheme B S hS).map p).appTop a = c)
    (hgen : definingIdealAt B S hS Y (preimageClosedSubspace f D) (op N.chart) = Ideal.span {c})
    (hflat : pointsMap B S hS Y.1 f.hom ybar.image ∈
      Set.range (pointsMap B S hS D.1.toFunctor D.1.ι) → IsFlatOverAtGeometricPoint B S hS f G ybar)
    (t : G.val.obj (op N.chart)) (n : ℕ) (hn : c ^ n • t = 0) :
    chartZariskiSectionGerm B S hS Y.2 N G ⊤ trivial
      (G.val.map (chartOpensTopHom B S hS Y N.chart).op t) = 0 := by
  subst hc
  refine eq_zero_of_pow_smul_eq_zero_of_flat (U₀ := chartScheme U)
    ((BigFppfOver.toScheme B S hS).map p) ha (chartPoint B S hS Y.1 N) _ _ n ?_ fun h ↦
      flat_chartZariskiModuleStalk_of_isFlatOverAtGeometricPoint B S hS f G N U p hp.symm
        (hflat (pointsMap_mem_range_of_not_isUnit_germ B S hS f D N hN _ hgen h))
  refine (chartZariskiSectionGerm_smul B S hS Y.2 N G ⊤ trivial
    (((BigFppfOver.toScheme B S hS).map p).appTop a ^ n) _).symm.trans ?_
  exact (congrArg (chartZariskiSectionGerm B S hS Y.2 N G ⊤ trivial)
    ((G.val.map_smul (chartOpensTopHom B S hS Y N.chart).op _ t).symm.trans
      ((congrArg (G.val.map (chartOpensTopHom B S hS Y N.chart).op) hn).trans
        (map_zero _)))).trans (map_zero _)

/-- Let `N` be an étale chart of `Y` around a geometric point, over a chart `W₀`.  If the
restriction to `N` of a section `s` over `W₀` has germ zero, then `s` vanishes on a neighbourhood of
the image `x` of the point. -/
private theorem mem_zeroImages_of_germ_eq_zero {Y : AlgebraicSpaces B S hS}
    (G : Modules.{u, u} B S hS Y.1 Y.2) {W₀ : SmallEtale B S hS Y.1} (s : G.val.obj (op W₀))
    {ybar : GeometricPoint B S hS Y.1} (N : SmallEtaleNeighborhood ybar) (π : N.chart ⟶ W₀)
    (x : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS Y.1).obj W₀)))
    (hx : (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS Y.1).map π)
      (chartPoint B S hS Y.1 N) = pointsToScheme B S hS ((SmallEtale.toOver B S hS Y.1).obj W₀) x)
    (h : chartZariskiSectionGerm B S hS Y.2 N G ⊤ trivial
      (G.val.map (chartOpensTopHom B S hS Y N.chart).op (G.val.map π.op s)) = 0) :
    x ∈ zeroImages B S hS Y.1 (moduleAddSheaf B S hS Y.1 Y.2 G) W₀ s := by
  obtain ⟨W', i, hw', hres⟩ :=
    exists_restrict_eq_zero_of_chartZariskiSectionGerm_eq_zero B S hS Y.2 N G ⊤
      trivial _ h
  have hι : (SmallEtale.toOver B S hS Y.1).map ((chartOpens B S hS N.chart).map i ≫
      chartOpensTopHom B S hS Y N.chart) = chartOpenOverι B S hS N.chart W' := by
    rw [Functor.map_comp]
    exact chartOpenOverMap_comp_ι B S hS N.chart i
  obtain ⟨v, hv⟩ : ∃ v : (BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS Y.1).obj ((chartOpens B S hS N.chart).obj W')),
      (BigFppfOver.toScheme B S hS).map (chartOpenOverι B S hS N.chart W') v =
        chartPoint B S hS Y.1 N := ⟨⟨_, hw'⟩, rfl⟩
  refine ⟨(chartOpens B S hS N.chart).obj W',
    ((chartOpens B S hS N.chart).map i ≫ chartOpensTopHom B S hS Y N.chart) ≫ π, ?_,
    (pointsEquivScheme B S hS _).symm v, injective_pointsToScheme B S hS _ ?_⟩
  · have h1 := G.val.map_comp_apply π.op
      ((chartOpens B S hS N.chart).map i ≫ chartOpensTopHom B S hS Y N.chart).op s
    have h2 := G.val.map_comp_apply (chartOpensTopHom B S hS Y N.chart).op
      ((chartOpens B S hS N.chart).map i).op (G.val.map π.op s)
    exact h1.trans (h2.trans hres)
  · have hb : pointsToScheme B S hS ((SmallEtale.toOver B S hS Y.1).obj
        ((chartOpens B S hS N.chart).obj W')) ((pointsEquivScheme B S hS _).symm v) = v :=
      (pointsEquivScheme B S hS _).apply_symm_apply _
    rw [pointsToScheme_pointsMap_yoneda, hb, Functor.map_comp (SmallEtale.toOver B S hS Y.1),
      Functor.map_comp (BigFppfOver.toScheme B S hS), Scheme.Hom.comp_apply, hι]
    exact (congrArg (fun v ↦ (BigFppfOver.toScheme B S hS).map
      ((SmallEtale.toOver B S hS Y.1).map π) v) hv).trans hx

/-- Let `D ⊆ X` be a closed subspace whose inverse images on the étale charts of `X` are effective
Cartier divisors, `f : Y ⟶ X` a morphism, and `G` a quasi-coherent `𝒪_Y`-module that is flat over
`X` at the geometric points of `Y` over `D`.  Then `G` has no nonzero section with support in
`f⁻¹(D)`. -/
theorem hasNoSectionsSupportedIn_preimage_of_isFlatOverAtGeometricPoint
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (D : ClosedSubspaces B S hS X.1)
    (hD : HasEffectiveCartierEtalePullbacks B S hS X D)
    (G : Modules.{u, u} B S hS Y.1 Y.2) (hG : G.IsQuasicoherentOnSite)
    (hflat : ∀ ybar : GeometricPoint B S hS Y.1,
      pointsMap B S hS Y.1 f.hom ybar.image ∈
          Set.range (pointsMap B S hS D.1.toFunctor D.1.ι) →
        IsFlatOverAtGeometricPoint B S hS f G ybar) :
    HasNoSectionsSupportedIn B S hS Y
      (subspacePointSet B S hS Y.1 (preimageClosedSubspace f D).1) G := by
  intro W₀ s hs
  have hzi : ∀ x, x ∈ zeroImages B S hS Y.1 (moduleAddSheaf B S hS Y.1 Y.2 G) W₀ s := by
    intro x
    obtain ⟨T, π, U, p, a, hp, hT, hU, ha, hgen, w, hw⟩ :=
      exists_affine_chartPair_isRegular_span_definingIdealAt B S hS f D hD W₀
        (pointsToScheme B S hS ((SmallEtale.toOver B S hS Y.1).obj W₀) x)
    obtain ⟨n, hn⟩ := (mem_primaryComponent_span_singleton_iff _ _).mp
      ((mem_supportedSectionsSubmodule_iff_mem_primaryComponent B S hS Y
        (preimageClosedSubspace f D) G hG T hT _ hgen (G.val.map π.op s)).mp
          ((mem_supportedSectionsSubmodule_iff B S hS Y.1 Y.2 _ G T _).mpr
            (sectionSupportedIn_restrict π s hs)))
    obtain ⟨ybar, q, hq, hyw⟩ := exists_geometricPoint_chartLift B S hS Y.2 T w
    exact mem_zeroImages_of_germ_eq_zero B S hS G s (ybar := ybar) ⟨T, q, hq⟩ π x
      ((congrArg _ hyw).trans hw)
      (germ_eq_zero_of_pow_smul_eq_zero B S hS f D G hG ⟨T, q, hq⟩ hT U hU p hp ha rfl hgen
        (hflat ybar) _ n hn)
  have hzero := eq_zero_of_imageInOpen_zeroImages B S hS Y.1
    (moduleAddSheaf B S hS Y.1 Y.2 G) W₀ s W₀ (𝟙 W₀) fun _ ↦ hzi _
  rwa [op_id, (moduleAddSheaf B S hS Y.1 Y.2 G).obj.map_id (op W₀)] at hzero

/-! ### The supported sections on the strict-transform fibre product -/

section Blowup

variable {A X A' : AlgebraicSpaces B S hS}

/-- If `F` is flat over `A` at the geometric points of `X` over `Z`, then its pullback to `X ×_A A'`
is flat over `A'` at the geometric points over `b⁻¹(Z)`. -/
theorem isFlatOverAtGeometricPoint_modulePullback_strictTransform (f : X ⟶ A) (b : A' ⟶ A)
    (Z : ClosedSubspaces B S hS A.1) (F : Modules.{u, u} B S hS X.1 X.2)
    (hflat : ∀ xbar : GeometricPoint B S hS X.1,
      pointsMap B S hS X.1 f.hom xbar.image ∈
          Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) →
        IsFlatOverAtGeometricPoint B S hS f F xbar)
    (wbar : GeometricPoint B S hS (strictTransformPullback B S hS f b).1)
    (hw : pointsMap B S hS (strictTransformPullback B S hS f b).1
        (strictTransformPullbackToBlowUp B S hS f b).hom wbar.image ∈
      Set.range (pointsMap B S hS (preimageClosedSubspace b Z).1.toFunctor
        (preimageClosedSubspace b Z).1.ι)) :
    IsFlatOverAtGeometricPoint B S hS (strictTransformPullbackToBlowUp B S hS f b)
      ((modulePullback B S hS (strictTransformPullbackToSource B S hS f b)).obj F) wbar := by
  have sq := AlgebraicSpaces.isPullback_fiberProduct B S hS f b
  have hcomp : pointsMap B S hS A'.1 b.hom
        (pointsMap B S hS (strictTransformPullback B S hS f b).1
          (strictTransformPullbackToBlowUp B S hS f b).hom wbar.image) =
      pointsMap B S hS X.1 f.hom
        (pointsMap B S hS (strictTransformPullback B S hS f b).1
          (strictTransformPullbackToSource B S hS f b).hom wbar.image) := by
    rw [← pointsMap_comp_apply, ← pointsMap_comp_apply]
    exact congrArg (fun k : strictTransformPullback B S hS f b ⟶ A ↦
      pointsMap B S hS (strictTransformPullback B S hS f b).1 k.hom wbar.image) sq.w.symm
  have hmem : pointsMap B S hS X.1 f.hom
      (pointsMap B S hS (strictTransformPullback B S hS f b).1
        (strictTransformPullbackToSource B S hS f b).hom wbar.image) ∈
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) := by
    rw [← hcomp]
    exact (range_pointsMap_preimage_ι B S hS b.hom Z.1).le hw
  exact isFlatOverAtGeometricPoint_modulePullback B S hS sq F wbar (hflat _ hmem)

/-- **Stacks 0865, part (2).**  Let `b : A' ⟶ A` be the blowup of `A` in `Z`, and `F` a
quasi-coherent module on `X` that is flat over `A` at the geometric points over `Z`.  Then the
pullback of `F` to `X ×_A A'` has no sections supported on the inverse image of the exceptional
divisor. -/
theorem supportedSections_exceptionalPreimage_ι_eq_zero_of_isFlatOverAtGeometricPoint
    (f : X ⟶ A) (b : A' ⟶ A) (Z : ClosedSubspaces B S hS A.1) (hb : IsBlowupAlong B S hS Z b)
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (hflat : ∀ xbar : GeometricPoint B S hS X.1,
      pointsMap B S hS X.1 f.hom xbar.image ∈
          Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) →
        IsFlatOverAtGeometricPoint B S hS f F xbar) :
    (supportedSectionsSubmodule B S hS (strictTransformPullback B S hS f b).1
        (strictTransformPullback B S hS f b).2
        (exceptionalPreimageSet B S hS f b (Z.1.preimage b.hom))
        ((modulePullback B S hS
          (strictTransformPullbackToSource B S hS f b)).obj F)).ι = 0 := by
  have hD : HasEffectiveCartierEtalePullbacks B S hS A' (preimageClosedSubspace b Z) :=
    hasEffectiveCartierEtalePullbacks_of_isEffectiveCartier B S hS A'
      (preimageClosedSubspace b Z) hb.isPullbackDefined
  have hQ : ((modulePullback B S hS
      (strictTransformPullbackToSource B S hS f b)).obj F).IsQuasicoherentOnSite :=
    isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite B S hS
      (strictTransformPullbackToSource B S hS f b) F hF
  have hno := hasNoSectionsSupportedIn_preimage_of_isFlatOverAtGeometricPoint B S hS
    (strictTransformPullbackToBlowUp B S hS f b) (preimageClosedSubspace b Z) hD _ hQ
    (isFlatOverAtGeometricPoint_modulePullback_strictTransform B S hS f b Z F hflat)
  ext W x
  exact hno W.unop x.1 ((mem_supportedSectionsSubmodule_iff B S hS
    (strictTransformPullback B S hS f b).1 (strictTransformPullback B S hS f b).2 _ _
    W.unop x.1).mp x.2)

end Blowup

end AlgebraicGeometry.Space

end
