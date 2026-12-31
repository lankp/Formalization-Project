/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Descent/QuasiCoherent/ChartRefinement.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.SmallEtaleCoveringSieves
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Thickening
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Topologies.SpacesEtaleStructureMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.Zariski
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Preliminaries.Categories.FiberedCategory.CategoryOfElements
public import Preliminaries.Categories.FiberedCategory.IdentityFunctor
public import Preliminaries.Categories.FiberedInGroupoids.Split
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme

/-!
# Refinements of étale charts by étale coverings

Let `fᵢ : Yᵢ ⟶ X` be étale morphisms of algebraic spaces that are jointly surjective.

## Main definitions

* `AlgebraicGeometry.Space.chartFibreProduct`: the fibre product of a morphism `Y ⟶ X` and an étale
  chart of `X`.
* `AlgebraicGeometry.Space.refinedChart`: the étale chart of `Y` given by an étale chart of this
  fibre product.

## Main results

* `AlgebraicGeometry.Space.exists_refinement_of_jointlySurjective`: every étale chart of `X` has a
  covering by étale charts of the `Yᵢ`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u v

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
variable {X : AlgebraicSpaces B S hS}

/-- The fibre product `Y ×_X W` of an algebraic space `Y` over `X` with the algebraic space
represented by an étale chart `W` of `X`. -/
def chartFibreProduct (W : SmallEtale B S hS X.1) {Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) :
    AlgebraicSpaces B S hS :=
  AlgebraicSpaces.fiberProduct B S hS g (chartToSpace B S hS X W)

/-- The projection `Y ×_X W ⟶ Y`. -/
def chartFibreProductFst (W : SmallEtale B S hS X.1) {Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) :
    (chartFibreProduct B S hS W g).1 ⟶ Y.1 :=
  pullback.fst g.hom (chartToSpace B S hS X W).hom

/-- The projection `Y ×_X W ⟶ W`, landing in the presheaf represented by the chart. -/
def chartFibreProductSnd (W : SmallEtale B S hS X.1) {Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) :
    (chartFibreProduct B S hS W g).1 ⟶ yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W) :=
  pullback.snd g.hom (chartToSpace B S hS X W).hom

/-- The two projections of `Y ×_X W` form a cartesian square of presheaves over `X`. -/
theorem isPullback_chartFibreProduct (W : SmallEtale B S hS X.1)
    {Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) :
    IsPullback (chartFibreProductFst B S hS W g) (chartFibreProductSnd B S hS W g) g.hom
      (chartToSpace B S hS X W).hom :=
  IsPullback.of_hasPullback g.hom (chartToSpace B S hS X W).hom

/-- The two projections of `Y ×_X W` have equal composites to `X`. -/
theorem chartFibreProduct_condition (W : SmallEtale B S hS X.1)
    {Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) :
    chartFibreProductFst B S hS W g ≫ g.hom =
      chartFibreProductSnd B S hS W g ≫ (chartToSpace B S hS X W).hom :=
  (isPullback_chartFibreProduct B S hS W g).w

/-- The first projection of `Y ×_X W` is étale. -/
theorem isEtale_chartFibreProductFst (W : SmallEtale B S hS X.1)
    {Y : AlgebraicSpaces B S hS} (g : Y ⟶ X) :
    IsEtale B S hS (chartFibreProductFst B S hS W g) :=
  isEtale_of_isPullback B S hS (ObjectProperty.homMk (chartFibreProductSnd B S hS W g))
    (ObjectProperty.homMk (chartFibreProductFst B S hS W g)) (chartToSpace B S hS X W) g
    (AlgebraicSpaces.isPullback_fiberProduct B S hS g (chartToSpace B S hS X W)).flip
    (isEtale_chartToSpace B S hS X W)

variable {Y : AlgebraicSpaces B S hS}

/-- The chart of `Y` attached to an étale chart `a` of the fibre product `Y ×_X W`: the composite
of `a` with the first projection. -/
def refinedChart (W : SmallEtale B S hS X.1) (g : Y ⟶ X) {T : BigFppfOver B S hS}
    (a : yoneda.obj T ⟶ (chartFibreProduct B S hS W g).1) (ha : IsEtale B S hS a) :
    SmallEtale B S hS Y.1 :=
  ⟨CostructuredArrow.mk (a ≫ chartFibreProductFst B S hS W g),
    (isEtale_iff_presheaf_of_yoneda B S hS _).1
      (isEtale_comp B S hS ha (isEtale_chartFibreProductFst B S hS W g))⟩

/-- The triangle over `X` of the morphism of charts attached to an étale chart `a` of `Y ×_X W`:
the Yoneda preimage of the second projection, composed with the structure morphism of `W`, is the
chart of `Y` defined by `a` composed with `g`. -/
theorem refinedChart_triangle (W : SmallEtale B S hS X.1) (g : Y ⟶ X)
    {T : BigFppfOver B S hS} (a : yoneda.obj T ⟶ (chartFibreProduct B S hS W g).1) :
    yoneda.map (Yoneda.fullyFaithful.preimage (a ≫ chartFibreProductSnd B S hS W g)) ≫
        (chartToSpace B S hS X W).hom =
      (a ≫ chartFibreProductFst B S hS W g) ≫ g.hom :=
  (congrArg (fun m ↦ m ≫ (chartToSpace B S hS X W).hom)
      (Yoneda.fullyFaithful.map_preimage (a ≫ chartFibreProductSnd B S hS W g))).trans
    (((Category.assoc a (chartFibreProductSnd B S hS W g)
          (chartToSpace B S hS X W).hom).trans
        (congrArg (fun m ↦ a ≫ m) (chartFibreProduct_condition B S hS W g).symm)).trans
      (Category.assoc a (chartFibreProductFst B S hS W g) g.hom).symm)

/-- The morphism of charts of `X` induced by an étale chart `a` of `Y ×_X W`: the chart of `Y` it
defines, postcomposed with `g`, maps to `W` through the second projection. -/
def refinedChartMap (W : SmallEtale B S hS X.1) (g : Y ⟶ X) (hg : IsEtale B S hS g.hom)
    {T : BigFppfOver B S hS} (a : yoneda.obj T ⟶ (chartFibreProduct B S hS W g).1)
    (ha : IsEtale B S hS a) :
    (smallEtalePostcomp B S hS g hg).obj (refinedChart B S hS W g a ha) ⟶ W :=
  ObjectProperty.homMk
    (CostructuredArrow.homMk
      (Yoneda.fullyFaithful.preimage (a ≫ chartFibreProductSnd B S hS W g))
      (refinedChart_triangle B S hS W g a))

/-- The morphism of the big fppf site underlying `AlgebraicGeometry.Space.refinedChartMap` is the
Yoneda preimage of the second projection, read on the étale chart `a`. -/
theorem yoneda_map_refinedChartMap (W : SmallEtale B S hS X.1) (g : Y ⟶ X)
    (hg : IsEtale B S hS g.hom) {T : BigFppfOver B S hS}
    (a : yoneda.obj T ⟶ (chartFibreProduct B S hS W g).1) (ha : IsEtale B S hS a) :
    yoneda.map ((SmallEtale.toOver B S hS X.1).map (refinedChartMap B S hS W g hg a ha)) =
      a ≫ chartFibreProductSnd B S hS W g :=
  Yoneda.fullyFaithful.map_preimage _

variable {I : Type v} (Yi : I → AlgebraicSpaces B S hS) (f : ∀ i, Yi i ⟶ X)

/-- A family of étale morphisms which is jointly surjective on points refines every chart: for a
chart `W` of the small étale site of `X` there are charts `V i` of the members `Y i` whose
postcomposites with the `f i` generate a covering sieve of `W`. -/
theorem exists_refinement_of_jointlySurjective (hf : ∀ i, IsEtale B S hS (f i).hom)
    (hsurj : ∀ x : points B S hS X.1, ∃ i, ∃ y : points B S hS (Yi i).1,
      pointsMap B S hS (Yi i).1 (f i).hom y = x)
    (W : SmallEtale B S hS X.1) :
    ∃ (V : ∀ i, SmallEtale B S hS (Yi i).1)
      (q : ∀ i, (smallEtalePostcomp B S hS (f i) (hf i)).obj (V i) ⟶ W),
      Sieve.ofArrows (fun i ↦ (smallEtalePostcomp B S hS (f i) (hf i)).obj (V i)) q ∈
        SmallEtale.topology B S hS X.1 W := by
  classical
  choose T a hasurj haetale using fun i ↦
    (chartFibreProduct B S hS W (f i)).property.exists_atlas
  have hae : ∀ i, IsEtale B S hS (a i) := fun i ↦
    (isEtale_iff_presheaf_of_yoneda B S hS (a i)).2 (haetale i)
  refine ⟨fun i ↦ refinedChart B S hS W (f i) (a i) (hae i),
    fun i ↦ refinedChartMap B S hS W (f i) (hf i) (a i) (hae i), ?_⟩
  refine (SmallEtale.mem_topology_iff_exists_mem_range ..).2 fun x ↦ ?_
  obtain ⟨w, hw⟩ :=
    surjective_pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj W) x
  obtain ⟨i, y, hy⟩ :=
    hsurj (pointsMap B S hS _ (chartToSpace B S hS X W).hom w)
  obtain ⟨z, hz, -⟩ := exists_points_of_isPullback B S hS
    (isPullback_chartFibreProduct B S hS W (f i)).flip w y hy.symm
  obtain ⟨t, ht⟩ := (presheafSurjective_iff_isSurjective_yoneda B S hS
    (chartFibreProduct B S hS W (f i)).1 (chartFibreProduct B S hS W (f i)).property
    (T i) (a i)).1 (hasurj i) z
  have key : pointsMap B S hS (yoneda.obj (T i))
      (yoneda.map ((SmallEtale.toOver B S hS X.1).map
        (refinedChartMap B S hS W (f i) (hf i) (a i) (hae i)))) t = w :=
    (congrArg (fun m ↦ pointsMap B S hS (yoneda.obj (T i)) m t)
        (yoneda_map_refinedChartMap B S hS W (f i) (hf i) (a i) (hae i))).trans
      ((congrFun (pointsMap_comp B S hS (yoneda.obj (T i)) (a i)
            (chartFibreProductSnd B S hS W (f i))) t).trans
        ((congrArg (pointsMap B S hS (chartFibreProduct B S hS W (f i)).1
            (chartFibreProductSnd B S hS W (f i))) ht).trans hz))
  refine ⟨_, _, Sieve.ofArrows_mk _ _ i, pointsToScheme B S hS (T i) t, ?_⟩
  exact (pointsToScheme_pointsMap_yoneda B S hS ((SmallEtale.toOver B S hS X.1).map
      (refinedChartMap B S hS W (f i) (hf i) (a i) (hae i))) t).symm.trans
    ((congrArg (pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj W)) key).trans hw)

/-- An étale covering of `X` refines every chart of the small étale site of `X`. -/
theorem exists_refinement_of_isEtaleCovering
    (hcov : IsEtaleCovering B S hS (fun i ↦ (Yi i).1) (fun i ↦ (f i).hom))
    (W : SmallEtale B S hS X.1) :
    ∃ (V : ∀ i, SmallEtale B S hS (Yi i).1)
      (q : ∀ i, (smallEtalePostcomp B S hS (f i) (hcov.etale i)).obj (V i) ⟶ W),
      Sieve.ofArrows (fun i ↦ (smallEtalePostcomp B S hS (f i) (hcov.etale i)).obj (V i)) q ∈
        SmallEtale.topology B S hS X.1 W :=
  exists_refinement_of_jointlySurjective B S hS Yi f hcov.etale
    (fun x ↦ Set.mem_iUnion.1 (hcov.jointly_surjective.symm ▸ Set.mem_univ x)) W

end AlgebraicGeometry.Space

end
