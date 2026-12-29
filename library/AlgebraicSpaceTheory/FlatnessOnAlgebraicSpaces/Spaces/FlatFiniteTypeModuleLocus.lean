/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatFiniteTypeModuleLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.ModuleFlatLocus

/-!
# The relative flat locus of a finite type module on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site which
is locally of finite presentation and let `F` be a quasi-coherent `𝒪_X`-module of finite type.
If the weakly associated points of `Y` are locally finite, then the locus `U` of points of `X`
at which `F` is flat over `Y` is open, and on `U` the module is of finite presentation and flat
over `Y`. This is Stacks 0DLR.

The locus is the union of the images of the flat loci of the commuting squares of étale scheme
charts of `f`, each of which is open by the scheme-level theorem Stacks 05IK
(`AlgebraicGeometry.isOpen_flatLocus`).

## Main definitions

* `AlgebraicGeometry.Space.pointOfEtaleChart` is the point of `X` determined by a point of an étale
  scheme chart of `X`.
* `AlgebraicGeometry.Space.chartModule` is the restriction of an `𝒪_X`-module to an étale
  scheme chart, read as a module on that scheme.
* `AlgebraicGeometry.Space.IsQuasicoherentOnCharts` and
  `AlgebraicGeometry.Space.IsFiniteTypeOnCharts` are the chartwise forms of quasi-coherence and
  of finite type, and
  `AlgebraicGeometry.Space.HasLocallyFiniteWeaklyAssociatedPointsOnCharts` the chartwise form
  of local finiteness of the weakly associated points.
* `AlgebraicGeometry.Space.chartFlatLocus` is the relative flat locus on one commuting square
  of étale scheme charts, and `AlgebraicGeometry.Space.flatLocus` the relative flat locus in
  the point space of `X`.
* `AlgebraicGeometry.Space.flatLocusOpenSubspace` is the subfunctor of `X` it cuts out.

## Implementation notes

A module on an algebraic space is compared with a module on a scheme only through
`AlgebraicGeometry.Space.restrictToChart`, so the hypotheses on `F` and on the weakly associated
points of `Y` are taken chartwise, as `AlgebraicGeometry.Space.IsFlatOver` takes flatness. The
chartwise condition on `Y` follows from the condition on one surjective étale chart by
`AlgebraicGeometry.Space.hasLocallyFiniteWeaklyAssociatedPointsOnCharts_of_isSurjectiveChart`.

The relative flat locus is the existential condition of clause (1) of Tag 05VU: some commuting
square of étale scheme charts through the point witnesses flatness. Its independence of the
chosen square needs `F` to be quasi-coherent on the small étale site, which is not assumed here,
so the assertions about the module are stated on the flat locus of a single square.

The module universe is the universe of the structure rings, as it must be for
`AlgebraicGeometry.Space.restrictToChart` to land in `AlgebraicGeometry.Scheme.Modules` of the
chart. `AlgebraicGeometry.Space.pointTopology` is made a local instance.

## References

* [Stacks Project, Tag 0DLR](https://stacks.math.columbia.edu/tag/0DLR)
* [Stacks Project, Tag 05IK](https://stacks.math.columbia.edu/tag/05IK)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of an étale scheme chart -/

/-- The point of an algebraic space determined by a point of one of its étale scheme charts. -/
noncomputable def pointOfEtaleChart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : SmallEtale B S hS X)
    (u : etaleChartScheme B S hS U) : points B S hS X :=
  pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom
    ((pointsEquivScheme B S hS U.obj.left).symm u)

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The chartwise hypotheses -/

/-- The restriction of a module on an algebraic space to an étale scheme chart, read as a
module on that scheme. -/
noncomputable abbrev chartModule (hX : IsAlgebraicSpace B S hS X)
    (F : Modules.{u, u} B S hS X hX) (U : SmallEtale B S hS X) :
    (etaleChartScheme B S hS U).Modules :=
  restrictToChart B S hS hX F U

/-- A module on an algebraic space is *quasi-coherent on charts* when its restriction to every
étale scheme chart is a quasi-coherent module on that scheme. -/
abbrev IsQuasicoherentOnCharts (hX : IsAlgebraicSpace B S hS X)
    (F : Modules.{u, u} B S hS X hX) : Prop :=
  ∀ U : SmallEtale B S hS X, (chartModule B S hS hX F U).IsQuasicoherent

/-- A module on an algebraic space is *of finite type on charts* when its restriction to every
étale scheme chart is a module of finite type on that scheme. -/
abbrev IsFiniteTypeOnCharts (hX : IsAlgebraicSpace B S hS X)
    (F : Modules.{u, u} B S hS X hX) : Prop :=
  ∀ U : SmallEtale B S hS X, (chartModule B S hS hX F U).IsFiniteType

/-! ### The flat locus -/

/-- The relative flat locus of a module on one commuting square of étale scheme charts: the
set of points of the source chart at which the restricted module is flat over the target
chart. -/
noncomputable abbrev chartFlatLocus (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    (F : Modules.{u, u} B S hS X hX) (d : ChartDiagram B S hS X Y f) :
    Set (etaleChartScheme B S hS d.U) :=
  _root_.AlgebraicGeometry.flatLocus ((BigFppfOver.toScheme B S hS).map d.g)
    (chartModule B S hS hX F d.U)

/-- The scheme morphism of a commuting square of étale scheme charts of a morphism locally of
finite presentation is locally of finite presentation. -/
theorem locallyOfFinitePresentation_chartDiagram {f : X ⟶ Y}
    (hf : IsLocallyOfFinitePresentation B S hS f) (d : ChartDiagram B S hS X Y f) :
    LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map d.g) :=
  hf d.U.obj.left d.V.obj.left d.U.obj.hom d.V.obj.hom d.g d.U.property d.V.property
    d.comm.symm

/-- The relative flat locus of a module on an algebraic space: the set of points `x` of the
source such that some commuting square of étale scheme charts through `x` witnesses flatness of
the restricted module over the target chart. -/
@[stacks 0DLR "the locus U of the statement: the points of the source at which the module is \
flat over the target, which is Tag 05VV (1), i.e. clause (1) of Tag 05VU"]
noncomputable def flatLocus (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X hX) : Set (points B S hS X) :=
  {x | ∃ (d : ChartDiagram B S hS X Y f) (u : etaleChartScheme B S hS d.U),
    pointOfEtaleChart B S hS d.U u = x ∧ u ∈ chartFlatLocus B S hS hX F d}

end AlgebraicGeometry.Space

end
