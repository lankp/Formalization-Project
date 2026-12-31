/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/RelativeSchemeCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.SurjectiveChartDiagram
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiDerivedSections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RelativeEtaleLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedRelativePerfect
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedModulePullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativelyPerfectAffineSections
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FiniteTorDimensionTriangle
import Preliminaries.Tags.StacksAttribute

/-!
# Relatively perfect complexes on algebraic spaces and étale charts

Let `f : X ⟶ Y` be a morphism of algebraic spaces that is flat and locally of finite presentation,
and `E` in `D_QCoh(𝒪_X)`. For a square of étale charts `U ⟶ V` over `f`, the restriction of `E` to
`U` comes from a complex `E_0` on the scheme `U`. Whether `E` is `Y`-perfect can be read from these
complexes.

## Main definitions

* `AlgebraicGeometry.Space.chartObject`: the complex `E_0`.

## Main results

* `AlgebraicGeometry.Space.isPerfectRelativeToCanonical_tfae_chartDiagram`: `E` is `Y`-perfect if
  and only if all `E_0` are `V`-perfect, if and only if one with surjective `U ⟶ X` is, and if and
  only if the derived sections are relatively perfect for all squares of affine charts.

## References

* [Stacks Project, Tag 0DKQ](https://stacks.math.columbia.edu/tag/0DKQ)
* [Stacks Project, Tag 071Q](https://stacks.math.columbia.edu/tag/071Q)
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Space.sheafTensor_additive_inverseImageRingedSite_over
  AlgebraicGeometry.Space.sheafTensor_obj_additive_inverseImageRingedSite_over
  AlgebraicGeometry.Space.hasMapBifunctor_sheafTensor_inverseImageRingedSite_over

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : X ⟶ Y)

/-- The tensor product of modules on a slice of the site of a chart square is additive in the first
argument. -/
local instance sheafTensor_additive_chartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (U : (inverseImageRingedSite B S hS (representedSpaceMap B S hS d.g)).C) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS d.g)).over U).O).Additive :=
  sheafTensor_additive_inverseImageRingedSite_over _ U

/-- The tensor product with a fixed module on a slice of the site of a chart square is additive. -/
local instance sheafTensor_obj_additive_chartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (U : (inverseImageRingedSite B S hS (representedSpaceMap B S hS d.g)).C)
    (M : RingedSite.Modules.{u + 1, u, u}
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS d.g)).over U)) :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS d.g)).over U).O).obj
        M).Additive :=
  sheafTensor_obj_additive_inverseImageRingedSite_over _ U M

/-- The total tensor products of complexes on a slice of the site of a chart square exist. -/
local instance hasMapBifunctor_sheafTensor_chartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (U : (inverseImageRingedSite B S hS (representedSpaceMap B S hS d.g)).C)
    (K L : CochainComplex (RingedSite.Modules.{u + 1, u, u}
      ((inverseImageRingedSite B S hS (representedSpaceMap B S hS d.g)).over U)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS (representedSpaceMap B S hS d.g)).over U).O)
      (ComplexShape.up ℤ) :=
  hasMapBifunctor_sheafTensor_inverseImageRingedSite_over _ U K L

/-- The morphism of charts `U ⟶ V` over a flat morphism of algebraic spaces is flat. -/
theorem flat_chartDiagram_g (hfl : IsFlat B S hS f.hom) (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    Flat ((BigFppfOver.toScheme B S hS).map d.g) :=
  hfl _ _ d.U.1.hom d.V.1.hom d.g d.U.2 d.V.2 d.comm.symm

/-- The square of algebraic spaces of a square of étale charts commutes. -/
theorem chartToSpace_comp_eq (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    chartToSpace B S hS X d.U ≫ f = representedSpaceMap B S hS d.g ≫ chartToSpace B S hS Y d.V :=
  ObjectProperty.hom_ext _ d.comm

/-- The complex `E_0 = Rε_*(E|_U)` on the scheme `U`, for an étale chart `U` of `X` and `ε` the
morphism from the small étale site to the Zariski site. -/
abbrev chartObject (U : SmallEtale B S hS X.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) :
    DerivedCategory (representedScheme B S hS
      ((SmallEtale.toOver B S hS X.1).obj U)).Modules :=
  (representedZariskiDerivedPushforward B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
    ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X U)).obj E)

/-- For `E` in `D_QCoh(𝒪_X)`, the isomorphism `Lε^* E_0 ≅ E|_U`. -/
def chartObjectIso (U : SmallEtale B S hS X.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E) :
    (representedZariskiDerivedPullback B S hS ((SmallEtale.toOver B S hS X.1).obj U)).obj
        (chartObject U E) ≅
      (smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X U)).obj E :=
  have := isIso_representedZariskiDerivedAdjunction_counit_app B S hS
    ((SmallEtale.toOver B S hS X.1).obj U)
    ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X U)).obj E)
    (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ (chartToSpace B S hS X U) E hE)
  asIso ((representedZariskiDerivedAdjunction B S hS
    ((SmallEtale.toOver B S hS X.1).obj U)).counit.app
      ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X U)).obj E))

variable (hfl : IsFlat B S hS f.hom) (hlfp : IsLocallyOfFinitePresentation B S hS f.hom)

/-- Relative perfectness is invariant under isomorphisms. -/
theorem isPerfectRelativeToCanonical_of_iso {K L : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)}
    (e : K ≅ L) (h : IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp K) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp L :=
  (isClosedUnderIsomorphisms_isPerfectRelativeToCanonical B S hS f hfl hlfp).of_iso e h

/-- Let `U ⟶ V` be a square of étale charts over `f`. The restriction `E|_U` is `V`-perfect if and
only if `E_0` is `V`-perfect on the scheme `U`. -/
theorem isPerfectRelativeToCanonical_chart_iff (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS (representedSpaceMap B S hS d.g)
        (isFlat_yoneda_map B S hS d.g (flat_chartDiagram_g f hfl d))
        (isLocallyOfFinitePresentation_yoneda_map B S hS d.g
          (locallyOfFinitePresentation_chartDiagram B S hS hlfp d))
        ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X d.U)).obj E) ↔
      haveI := flat_chartDiagram_g f hfl d
      haveI := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
      ((BigFppfOver.toScheme B S hS).map d.g).IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
          (RingedSpace.inverseImage
            (representedScheme B S hS
              ((SmallEtale.toOver B S hS Y.1).obj d.V)).toRingedSpace
            ((BigFppfOver.toScheme B S hS).map d.g).base))
        (chartObject d.U E) := by
  have := flat_chartDiagram_g f hfl d
  have := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
  refine Iff.trans ?_ (isPerfectRelativeToCanonical_representedZariskiDerivedPullback_iff d.g
    (isFlat_yoneda_map B S hS d.g (flat_chartDiagram_g f hfl d))
    (isLocallyOfFinitePresentation_yoneda_map B S hS d.g
      (locallyOfFinitePresentation_chartDiagram B S hS hlfp d)) (chartObject d.U E))
  exact ⟨isPerfectRelativeToCanonical_of_iso _ _ _ (chartObjectIso d.U E hE).symm,
    isPerfectRelativeToCanonical_of_iso _ _ _ (chartObjectIso d.U E hE)⟩

/-- If `E` in `D_QCoh(𝒪_X)` is `Y`-perfect, then `E_0` is `V`-perfect for every square of étale
charts `U ⟶ V` over `f`. -/
theorem isPerfectRelativeTo_chartObject_of_isPerfectRelativeToCanonical
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E)
    (hK : IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp E)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    haveI := flat_chartDiagram_g f hfl d
    haveI := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
    ((BigFppfOver.toScheme B S hS).map d.g).IsPerfectRelativeTo
      (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
        (RingedSpace.inverseImage
          (representedScheme B S hS
            ((SmallEtale.toOver B S hS Y.1).obj d.V)).toRingedSpace
          ((BigFppfOver.toScheme B S hS).map d.g).base))
      (chartObject d.U E) :=
  (isPerfectRelativeToCanonical_chart_iff f hfl hlfp d E hE).1
    (isPerfectRelativeToCanonical_smallEtaleDerivedModulePullback_of_isEtale
      (chartToSpace B S hS X d.U) (representedSpaceMap B S hS d.g) f (chartToSpace B S hS Y d.V)
      hfl hlfp _ _ (isEtale_chartToSpace B S hS X d.U) (isEtale_chartToSpace B S hS Y d.V)
      (chartToSpace_comp_eq f d) E hK)

/-- If `E_0` is `V`-perfect for a square of étale charts `U ⟶ V` over `f` with `U ⟶ X` surjective,
then `E` in `D_QCoh(𝒪_X)` is `Y`-perfect. -/
theorem isPerfectRelativeToCanonical_of_isPerfectRelativeTo_chartObject
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) (hsurj : IsSurjective B S hS d.U.1.hom)
    (h : haveI := flat_chartDiagram_g f hfl d
      haveI := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
      ((BigFppfOver.toScheme B S hS).map d.g).IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
          (RingedSpace.inverseImage
            (representedScheme B S hS
              ((SmallEtale.toOver B S hS Y.1).obj d.V)).toRingedSpace
            ((BigFppfOver.toScheme B S hS).map d.g).base))
        (chartObject d.U E)) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp E :=
  isPerfectRelativeToCanonical_of_isEtale_of_isSurjective
    (chartToSpace B S hS X d.U) (representedSpaceMap B S hS d.g) f (chartToSpace B S hS Y d.V)
    hfl hlfp _ _ (isEtale_chartToSpace B S hS X d.U) hsurj (isEtale_chartToSpace B S hS Y d.V)
    (chartToSpace_comp_eq f d) E ((isPerfectRelativeToCanonical_chart_iff f hfl hlfp d E hE).2 h)

omit hfl hlfp in
/-- The complex `E_0` has quasi-coherent cohomology. -/
theorem isQuasicoherent_homology_chartObject (U : SmallEtale B S hS X.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E) (q : ℤ) :
    ((DerivedCategory.homologyFunctor _ q).obj (chartObject U E)).IsQuasicoherent :=
  isQuasicoherent_homology_representedZariskiDerivedPushforward_obj B S hS _ _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ (chartToSpace B S hS X U) E hE) q

/-- Let `U ⟶ V` be a square of affine étale charts over `f`. The complex `E_0` is `V`-perfect if and
only if `RΓ(U, E)` is pseudo-coherent over the functions on `U` and of finite Tor dimension over
those on `V`. -/
theorem isPerfectRelativeTo_chartObject_iff_of_isAffine (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj d.U))]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.V))]
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E) :
    (haveI := flat_chartDiagram_g f hfl d;
      haveI := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
      ((BigFppfOver.toScheme B S hS).map d.g).IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
          (RingedSpace.inverseImage
            (representedScheme B S hS
              ((SmallEtale.toOver B S hS Y.1).obj d.V)).toRingedSpace
            ((BigFppfOver.toScheme B S hS).map d.g).base))
        (chartObject d.U E)) ↔
      DCAG.PseudoCoherence.IsPseudoCoherent
          ((representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj d.U)).obj
            ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X d.U)).obj E)) ∧
        DCAG.TorAmplitude.HasFiniteTorDimensionCanonical
          Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.V), ⊤)
          ((ModuleCat.restrictScalars
            ((BigFppfOver.toScheme B S hS).map d.g).appTop.hom).mapDerivedCategory.obj
            ((representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj d.U)).obj
              ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X d.U)).obj E))) := by
  have := flat_chartDiagram_g f hfl d
  have := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
  obtain ⟨e⟩ := nonempty_representedAffineDerivedSections_representedZariskiDerivedPullback_iso
    ((SmallEtale.toOver B S hS X.1).obj d.U) (chartObject d.U E)
    (isQuasicoherent_homology_chartObject d.U E hE)
  let e' := (representedAffineDerivedSections B S hS
      ((SmallEtale.toOver B S hS X.1).obj d.U)).mapIso (chartObjectIso d.U E hE).symm ≪≫ e
  refine ((BigFppfOver.toScheme B S hS).map d.g).isPerfectRelativeTo_iff_derivedSections_of_isAffine
    (chartObject d.U E) (isQuasicoherent_homology_chartObject d.U E hE) |>.trans
    (and_congr ⟨fun h => h.ofIso e'.symm, fun h => h.ofIso e'⟩ ?_)
  exact ⟨DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_of_iso ((ModuleCat.restrictScalars
      ((BigFppfOver.toScheme B S hS).map d.g).appTop.hom).mapDerivedCategory.mapIso e'.symm),
    DCAG.TorAmplitude.hasFiniteTorDimensionCanonical_of_iso ((ModuleCat.restrictScalars
      ((BigFppfOver.toScheme B S hS).map d.g).appTop.hom).mapDerivedCategory.mapIso e')⟩

/-- The restriction of a square of étale charts `g : U ⟶ V` over `f` to opens `U' ⊆ U` and `V' ⊆ V`
with `g(U') ⊆ V'`. -/
private def restrictChartDiagram (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (U' : (etaleChartScheme B S hS d.U).Opens) (V' : (etaleChartScheme B S hS d.V).Opens)
    (h : U' ≤ (BigFppfOver.toScheme B S hS).map d.g ⁻¹ᵁ V') :
    ChartDiagram B S hS X.1 Y.1 f.hom where
  U := (chartOpens B S hS d.U).obj U'
  V := (chartOpens B S hS d.V).obj V'
  g := Over.homMk (U := chartOpenOver B S hS d.U U') (V := chartOpenOver B S hS d.V V')
    (ObjectProperty.homMk (((BigFppfOver.toScheme B S hS).map d.g).resLE V' U' h)) (by
      apply ObjectProperty.hom_ext
      change ((BigFppfOver.toScheme B S hS).map d.g).resLE V' U' h ≫ V'.ι ≫ _ = U'.ι ≫ _
      rw [← Category.assoc, Scheme.Hom.resLE_comp_ι, Category.assoc]
      exact congrArg (U'.ι ≫ ·) (congrArg (fun φ => φ.hom) (Over.w d.g)))
  comm := by
    change (yoneda.map (chartOpenOverι B S hS d.U U') ≫ d.U.obj.hom) ≫ f.hom =
      yoneda.map _ ≫ yoneda.map (chartOpenOverι B S hS d.V V') ≫ d.V.obj.hom
    rw [Category.assoc, d.comm, ← Category.assoc, ← Category.assoc, ← Functor.map_comp,
      ← Functor.map_comp]
    exact congrArg (yoneda.map · ≫ d.V.obj.hom)
      (Over.OverMorphism.ext (ObjectProperty.hom_ext _ (Scheme.Hom.resLE_comp_ι _ _).symm))

/-- Let `U'` be an open of an étale chart `U`. A point of the algebraic space `U` whose point of the
scheme `U` is in `U'` is the image of a point of `U'`. -/
private theorem exists_pointsMap_chartOpenOverι_eq (U : SmallEtale B S hS X.1)
    (U' : (etaleChartScheme B S hS U).Opens) (y : points B S hS (yoneda.obj U.obj.left))
    (hy : pointsToScheme B S hS U.obj.left y ∈ U') :
    ∃ z : points B S hS (yoneda.obj (chartOpenOver B S hS U U')),
      pointsMap B S hS _ (yoneda.map (chartOpenOverι B S hS U U')) z = y := by
  refine ⟨(pointsEquivScheme B S hS (chartOpenOver B S hS U U')).symm ⟨_, hy⟩, ?_⟩
  apply injective_pointsToScheme B S hS
  rw [pointsToScheme_pointsMap_yoneda]
  exact congrArg ((BigFppfOver.toScheme B S hS).map (chartOpenOverι B S hS U U'))
    ((pointsEquivScheme B S hS (chartOpenOver B S hS U U')).apply_symm_apply ⟨_, hy⟩)

omit hfl hlfp in
/-- Every point of `X` is in the image of `U` for some square of affine étale charts `U ⟶ V` over
`f`. -/
theorem exists_affine_chartDiagram (x : points B S hS X.1) :
    ∃ d : ChartDiagram B S hS X.1 Y.1 f.hom,
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj d.U)) ∧
        IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.V)) ∧
          ∃ y : points B S hS (chartSpace B S hS X d.U).1,
            pointsMap B S hS _ (chartToSpace B S hS X d.U).hom y = x := by
  obtain ⟨d₀, hsurj, -⟩ := exists_surjective_chartDiagram B S hS f
  obtain ⟨y₀, hy₀⟩ := hsurj x
  set u := pointsToScheme B S hS d₀.U.obj.left y₀
  set g₀ := (BigFppfOver.toScheme B S hS).map d₀.g
  obtain ⟨V', hV', hgu, -⟩ := exists_isAffineOpen_mem_and_subset (x := g₀ u)
    (U := (⊤ : (etaleChartScheme B S hS d₀.V).Opens)) trivial
  obtain ⟨U', hU', huU', hU'le'⟩ := exists_isAffineOpen_mem_and_subset (x := u)
    (U := g₀ ⁻¹ᵁ V') hgu
  have hU'le : U' ≤ g₀ ⁻¹ᵁ V' := hU'le'
  refine ⟨restrictChartDiagram f d₀ U' V' hU'le, hU', hV', ?_⟩
  obtain ⟨y, hy⟩ := exists_pointsMap_chartOpenOverι_eq d₀.U U' y₀ huU'
  refine ⟨y, ?_⟩
  change pointsMap B S hS _ (yoneda.map (chartOpenOverι B S hS d₀.U U') ≫ d₀.U.obj.hom) _ = x
  rw [pointsMap_comp, Function.comp_apply, hy, hy₀]

/-- If some square of étale charts `U ⟶ V` over `f` with `U ⟶ X` surjective has a `V`-perfect `E_0`,
then `E` is `Y`-perfect. -/
theorem isPerfectRelativeToCanonical_of_exists_chartDiagram
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E)
    (h : ∃ d : ChartDiagram B S hS X.1 Y.1 f.hom, IsSurjective B S hS d.U.1.hom ∧
      haveI := flat_chartDiagram_g f hfl d
      haveI := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
      ((BigFppfOver.toScheme B S hS).map d.g).IsPerfectRelativeTo
        (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
          (RingedSpace.inverseImage
            (representedScheme B S hS
              ((SmallEtale.toOver B S hS Y.1).obj d.V)).toRingedSpace
            ((BigFppfOver.toScheme B S hS).map d.g).base))
        (chartObject d.U E)) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp E := by
  obtain ⟨d, hd, h⟩ := h
  exact isPerfectRelativeToCanonical_of_isPerfectRelativeTo_chartObject f hfl hlfp E hE d hd h

/-- If `RΓ(U, E)` is relatively perfect over the functions on `V` for every square of affine étale
charts `U ⟶ V` over `f`, then `E` in `D_QCoh(𝒪_X)` is `Y`-perfect. -/
theorem isPerfectRelativeToCanonical_of_forall_isAffine_chartDiagram
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E)
    (h : ∀ (d : ChartDiagram B S hS X.1 Y.1 f.hom)
      [IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj d.U))]
      [IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.V))],
      DCAG.PseudoCoherence.IsPseudoCoherent
          ((representedAffineDerivedSections B S hS ((SmallEtale.toOver B S hS X.1).obj d.U)).obj
            ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X d.U)).obj E)) ∧
        DCAG.TorAmplitude.HasFiniteTorDimensionCanonical
          Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.V), ⊤)
          ((ModuleCat.restrictScalars
            ((BigFppfOver.toScheme B S hS).map d.g).appTop.hom).mapDerivedCategory.obj
            ((representedAffineDerivedSections B S hS
              ((SmallEtale.toOver B S hS X.1).obj d.U)).obj
              ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X d.U)).obj E)))) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp E := by
  refine isPerfectRelativeToCanonical_of_forall_isEtale f hfl hlfp
    (ι := {d : ChartDiagram B S hS X.1 Y.1 f.hom //
      IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj d.U)) ∧
        IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.V))})
    (fun d => chartToSpace B S hS X d.1.U) (fun d => representedSpaceMap B S hS d.1.g)
    (fun d => chartToSpace B S hS Y d.1.V)
    (fun d => isFlat_yoneda_map B S hS d.1.g (flat_chartDiagram_g f hfl d.1))
    (fun d => isLocallyOfFinitePresentation_yoneda_map B S hS d.1.g
      (locallyOfFinitePresentation_chartDiagram B S hS hlfp d.1))
    (fun d => isEtale_chartToSpace B S hS X d.1.U) (fun x => ?_)
    (fun d => isEtale_chartToSpace B S hS Y d.1.V) (fun d => chartToSpace_comp_eq f d.1) E
    (fun d => ?_)
  · obtain ⟨d, hU, hV, y, hy⟩ := exists_affine_chartDiagram f x
    exact ⟨⟨d, hU, hV⟩, y, hy⟩
  · obtain ⟨d, hU, hV⟩ := d
    exact (isPerfectRelativeToCanonical_chart_iff f hfl hlfp d E hE).2
      ((isPerfectRelativeTo_chartObject_iff_of_isAffine f hfl hlfp d E hE).2 (h d))

/-- Let `f : X ⟶ Y` be flat and locally of finite presentation and `E` in `D_QCoh(𝒪_X)`. For a
square of étale charts `U ⟶ V` over `f` let `E_0` be the complex on the scheme `U` of the
restriction of `E`. The following are equivalent: 1. `E` is `Y`-perfect; 2. for every such square
`E_0` is `V`-perfect; 3. for some such square with `U ⟶ X` surjective `E_0` is `V`-perfect; 4. for
every such square with `U` and `V` affine, `RΓ(U, E)` is relatively perfect over the functions on
`V`. -/
@[stacks 0DKQ]
theorem isPerfectRelativeToCanonical_tfae_chartDiagram
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2)) (hE : QcohDerived B S hS X E) :
    List.TFAE
      [IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hfl hlfp E,
        ∀ d : ChartDiagram B S hS X.1 Y.1 f.hom,
          haveI := flat_chartDiagram_g f hfl d
          haveI := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
          ((BigFppfOver.toScheme B S hS).map d.g).IsPerfectRelativeTo
            (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
              (RingedSpace.inverseImage
                (representedScheme B S hS
                  ((SmallEtale.toOver B S hS Y.1).obj d.V)).toRingedSpace
                ((BigFppfOver.toScheme B S hS).map d.g).base))
            (chartObject d.U E),
        ∃ d : ChartDiagram B S hS X.1 Y.1 f.hom, IsSurjective B S hS d.U.1.hom ∧
          haveI := flat_chartDiagram_g f hfl d
          haveI := locallyOfFinitePresentation_chartDiagram B S hS hlfp d
          ((BigFppfOver.toScheme B S hS).map d.g).IsPerfectRelativeTo
            (RingedSpace.canonicalCertifiedDerivedSheafTensoringFamily.{u + 1, u}
              (RingedSpace.inverseImage
                (representedScheme B S hS
                  ((SmallEtale.toOver B S hS Y.1).obj d.V)).toRingedSpace
                ((BigFppfOver.toScheme B S hS).map d.g).base))
            (chartObject d.U E),
        ∀ (d : ChartDiagram B S hS X.1 Y.1 f.hom)
          [IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj d.U))]
          [IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.V))],
          DCAG.PseudoCoherence.IsPseudoCoherent
              ((representedAffineDerivedSections B S hS
                ((SmallEtale.toOver B S hS X.1).obj d.U)).obj
                ((smallEtaleDerivedModulePullback B S hS (chartToSpace B S hS X d.U)).obj E)) ∧
            DCAG.TorAmplitude.HasFiniteTorDimensionCanonical
              Γ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS Y.1).obj d.V), ⊤)
              ((ModuleCat.restrictScalars
                ((BigFppfOver.toScheme B S hS).map d.g).appTop.hom).mapDerivedCategory.obj
                ((representedAffineDerivedSections B S hS
                  ((SmallEtale.toOver B S hS X.1).obj d.U)).obj
                  ((smallEtaleDerivedModulePullback B S hS
                    (chartToSpace B S hS X d.U)).obj E)))] := by
  tfae_have 1 → 2 := fun h d =>
    isPerfectRelativeTo_chartObject_of_isPerfectRelativeToCanonical f hfl hlfp E hE h d
  tfae_have 2 → 3 := fun h => by
    obtain ⟨d, hd, -⟩ := exists_surjective_chartDiagram B S hS f
    exact ⟨d, hd, h d⟩
  tfae_have 3 → 1 := isPerfectRelativeToCanonical_of_exists_chartDiagram f hfl hlfp E hE
  tfae_have 2 → 4 := fun h d _ _ =>
    (isPerfectRelativeTo_chartObject_iff_of_isAffine f hfl hlfp d E hE).1 (h d)
  tfae_have 4 → 1 :=
    isPerfectRelativeToCanonical_of_forall_isAffine_chartDiagram f hfl hlfp E hE
  tfae_finish

end AlgebraicGeometry.Space

end
