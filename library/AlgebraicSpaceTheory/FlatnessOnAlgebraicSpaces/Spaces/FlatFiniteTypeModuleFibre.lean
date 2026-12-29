/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatFiniteTypeModuleFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatFiniteTypeModuleLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPointEquiv
public import Mathlib.Topology.Maps.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.LimitsOfSchemes.FibreSeparation.Basic
public import Preliminaries.SetTheory.Cutoff
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactTopology
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactPointsConditions

/-!
# Openness in a fibre of the relative flat locus on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site which is
locally of finite type, let `F` be a quasi-coherent `𝒪_X`-module of finite type and let `y` be a
point of `|Y|` which has a quasi-compact field-valued representative — condition (5) of
Stacks 03JV, which holds at every point of a decent algebraic space. Inside the set-theoretic
fibre `f^{-1}({y}) ⊆ |X|`, with its subspace topology, the points at which `F` is flat over `Y`
form an open subset. This is Stacks 0CWK. The source asks nothing of `y`, and without a
condition on `y` the statement is false:
`DCAG.Examples.NonOpenFlatLocusSpace.not_isOpen_flatLocus_setFibre_of_free_shift`
exhibits an algebraic space, a morphism to it locally of finite type, a quasi-coherent
module of finite type on its source and a point of its target at which the unrestricted
statement fails.

## Main results

* `AlgebraicGeometry.Space.isFlatOverAtOnChartDiagram_iff_mem_flatLocus` is chart independence
  of flatness over the target at a point, read off Stacks 05VU: on every commuting square of
  étale scheme charts, flatness of the restricted module at a point of the source chart is
  membership of the image point in the relative flat locus of Stacks 05VV.
* `AlgebraicGeometry.Space.exists_etaleChart_covering_setFibre` chooses, for an étale scheme
  chart `(V, v)` of the target above `y`, an étale scheme chart of the source over `V` whose
  points cover the set-theoretic fibre over `y`.
* `AlgebraicGeometry.Space.isOpen_flatLocus_setFibre` is **Stacks 0CWK** at a point with a
  quasi-compact field-valued representative, which is as far as the source's statement is true;
  `AlgebraicGeometry.Space.isOpen_flatLocus_setFibre_of_hasUniquePointInSomeChart` is the form
  of it for a target chart with a single point above `y`, and
  `AlgebraicGeometry.Space.isOpen_flatLocus_setFibre_of_isDecentSpace` the form for a decent
  target.

## Implementation notes

The pointwise flatness predicate is `AlgebraicGeometry.Space.flatLocus`, the some-chart form of
Stacks 05VV part (1); Stacks 05VU, in the form
`AlgebraicGeometry.Space.isFlatOverAt_exists_chartDiagram_iff_isFlatOverAtGeometricPoint`,
shows that it does not depend on the chart, and that independence is what the proof below needs.
Quasi-coherence of the module is assumed on the small étale site, as Stacks 05VU requires, and
the chartwise quasi-coherence that the scheme-level Stacks 05M9 needs is derived from it by
`AlgebraicGeometry.Space.isQuasicoherent_restrictToChart`. Finite type is assumed chartwise, as
`AlgebraicGeometry.Space.IsFiniteTypeOnCharts`; for a quasi-coherent module this is equivalent
to finite type on the small étale site by
`AlgebraicGeometry.Space.isFiniteTypeOnSite_iff_isFiniteTypeOnCharts`, so the hypotheses are
those of the source.

The topological step of the source's proof is that `|U_v| → f^{-1}({y})` is an open map for a
scheme `U` surjective and étale over `V ×_Y X`, and that step does not hold for an arbitrary
point of an arbitrary algebraic space. What makes it correct is that the preimage of the fibre in
the chart of the source is the single scheme-theoretic fibre `U_v`, and that holds exactly when
`v` is the only point of `V` above `y`, which is the condition
`AlgebraicGeometry.Space.HasUniquePointInSomeChart` on the target.

The proof of Stacks 0AC8 produces such a chart by shrinking an affine one, using that `y` has a
quasi-compact field-valued representative; that shrinking step is
`AlgebraicGeometry.Space.exists_etale_chart_singleton_fibre_of_isQuasiCompact_fieldMorphism`.
The condition is not vacuous for this argument: for the non-decent space `𝔸^1_ℚ/ℤ` and the image
`y` of the origin, every nonempty étale scheme chart has infinitely many points above `y`, since
a `ℤ`-torsor over a connected scheme is trivial, so such a chart is covered by one whose
composite to `𝔸^1_ℚ` is étale, and the image of an étale morphism to `𝔸^1_ℚ` is a nonempty open,
hence omits only finitely many of the integral points whose orbit `y` is.

A condition at `y` cannot be dropped: the statement of Stacks 0CWK, and not only its proof, fails at
a point with no quasi-compact field-valued representative. That is
`DCAG.Examples.NonOpenFlatLocusSpace.not_isOpen_flatLocus_setFibre_of_free_shift`, which exhibits
a big fppf site, a morphism of algebraic spaces locally of finite type over `Spec ℚ`, a
quasi-coherent module of finite type on its source and a point of its target satisfying every
hypothesis of `AlgebraicGeometry.Space.isOpen_flatLocus_setFibre` except the one on `y`, and at
which the conclusion fails. The hypothesis-carrying form of it is
`DCAG.Examples.NonOpenFlatLocusSpace.not_isOpen_setOf_mem_flatLocus`.

In that counterexample `A = ℚ[t, u_i (i ∈ ℤ)]/((t - i) u_i : i ∈ ℤ)`, the integers act on
`Spec A` over `Spec ℚ` by `t ↦ t - n`, `u_i ↦ u_{i + n}`
(`DCAG.Examples.NonOpenFlatLocusSpace.shiftAction`), and `Y = Spec A / ℤ` with
`f : Spec A ⟶ Y` the quotient map (`…fmap`), locally of finite type by
`…isLocallyOfFiniteType_fmap`. The module is `F = A ⧸ I` with `I = (u_i : i ≥ 1)`
(`…Fm`), of finite type on charts by `…isFiniteTypeOnCharts_Fm`, and `y`
is the image of the `ℚ`-point `p_0 = (t) + (u_i : i ∈ ℤ)` (`…ybase`).

The argument has three inputs. The freeness of the action on residue fields —
condition (*) of Stacks 02Z2, which makes the graph relation an étale equivalence relation and
the quotient an algebraic space by Stacks 02WW — is
`DCAG.Examples.NonOpenFlatLocusSpace.shiftAction_residueFieldFaithful`: the
`n`-th shift translates the global section `t` by `n ∈ ℚ^×`, so it fixes no point of `Spec A`
at all. That the set-theoretic fibre over `y` is the single orbit `{p_m : m ∈ ℤ}` of the
maximal ideals `p_m = (t - m) + (u_i : i ∈ ℤ)` is
`DCAG.Examples.NonOpenFlatLocusSpace.fibre_eq_range_ptPoint`, which is Stacks
03BW for a group action in the form
`AlgebraicGeometry.Space.exists_smul_of_pointsMap_actionProjection_eq`. And the commutative
algebra is `DCAG.Examples.NonOpenFlatLocus.not_isOpen_flatLocus`, which says that `F` localizes
flatly at `p_m` exactly for `m ≤ 0`, while `p_0` lies in the closure of `{p_m : m ≥ 1}`, so that
locus is not open in the subspace `{p_m : m ∈ ℤ}` of `|Spec A|`. The transport between the two is
`DCAG.Examples.NonOpenFlatLocusSpace.mem_flatLocus_iff_isFlatAt`, which reads
Stacks 05VU at the square of étale scheme charts whose vertical map is the identity of
`Spec A`.

The hypothesis of Stacks 0CWK below is exactly what fails there:
`DCAG.Examples.NonOpenFlatLocusSpace.not_hasQuasiCompactFieldRepresentative_ybase`
derives from the counterexample, by the theorem below, that `y` has no quasi-compact
field-valued representative.

That counterexample needs `F` of finite type and not of finite presentation, which is the same
gap that makes Stacks 05M9 a statement about one fibre rather than about `X`: for a module of
finite presentation over a morphism locally of finite presentation the flat locus is open in all
of `|X|` by Stacks 05WV, available as
`AlgebraicGeometry.Space.isOpen_flatLocus_of_isFinitePresentationOnCharts`, and openness in
every set-theoretic fibre follows from it with no condition on `y`.

Once the chart is chosen the argument is the source's. The chart of the source is a surjective
étale atlas of `X` based changed along the chart of the target, which covers the fibre by Tag
03H4; the preimage of the fibre in it is the scheme-theoretic fibre over `v`, on which Stacks
05M9 gives openness; and an étale chart is open on points by Tag 03BX, which turns openness in
the preimage into openness in the fibre.

`AlgebraicGeometry.Space.pointTopology` of Tag 03BY is a plain definition rather than an
instance and is made a local instance here.

## References

* [Stacks Project, Tag 0CWK](https://stacks.math.columbia.edu/tag/0CWK)
* [Stacks Project, Tag 05M9](https://stacks.math.columbia.edu/tag/05M9)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
* [Stacks Project, Tag 03I8](https://stacks.math.columbia.edu/tag/03I8)
* [Stacks Project, Tag 0AC8](https://stacks.math.columbia.edu/tag/0AC8)
* [Stacks Project, Tag 02WW](https://stacks.math.columbia.edu/tag/02WW)
* [Stacks Project, Tag 05WV](https://stacks.math.columbia.edu/tag/05WV)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of a chart and the comparison map -/

/-- A point of an étale scheme chart lies above the point of the algebraic space it
determines. -/
theorem chartPoint_pointOfEtaleChart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (U : SmallEtale B S hS X) (u : etaleChartScheme B S hS U) :
    ChartPoint B S hS U.obj.left U.obj.hom u (pointOfEtaleChart B S hS U u) := by
  have h := chartPoint_pointsToScheme B S hS U.obj.left U.obj.hom
    ((pointsEquivScheme B S hS U.obj.left).symm u)
  have hu : pointsToScheme B S hS U.obj.left
      ((pointsEquivScheme B S hS U.obj.left).symm u) = u :=
    (pointsEquivScheme B S hS U.obj.left).apply_symm_apply u
  rwa [hu] at h

/-! ### Chart independence of flatness at a point -/

variable {X Y : AlgebraicSpaces B S hS}

/-- On a commuting square of étale scheme charts, flatness of the restricted module at a point
of the source chart above a geometric point is flatness of the geometric stalk over the étale
local ring of the target. This is Stacks 05VU read at an arbitrary point of an arbitrary square
rather than at the chosen lift of the geometric point. -/
private theorem isFlatOverAtOnChartDiagram_iff_of_chartPoint (f : X ⟶ Y)
    (Fm : Modules.{u, u} B S hS X.1 X.2) [Fm.IsQuasicoherentOnSite]
    (xbar : GeometricPoint B S hS X.1) (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (u : etaleChartScheme B S hS d.U)
    (hcp : ChartPoint B S hS d.U.obj.left d.U.obj.hom u xbar.image) :
    IsFlatOverAtOnChartDiagram B S hS X.2 Fm d u ↔
      IsFlatOverAtGeometricPoint B S hS f Fm xbar := by
  obtain ⟨q, hq, hqu⟩ := exists_chartLift_of_chartPoint B S hS X.2 xbar d.U u hcp
  subst hqu
  exact isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS f Fm
    ⟨d.U, q, hq⟩ d.V d.g d.comm

/-- **Chart independence of flatness over the target at a point.** On every commuting square of
étale scheme charts, flatness of the restriction of a quasi-coherent module at a point of the
source chart is membership of the image point in the relative flat locus of Stacks 05VV. This
is Stacks 05VU read on a chart: the some-chart condition defining
`AlgebraicGeometry.Space.flatLocus` is tested on any one square through the point.

Stacks 05VU itself — the equivalence of that some-chart condition with flatness of the geometric
stalk over the étale local ring of the target — is
`AlgebraicGeometry.Space.isFlatOverAt_exists_chartDiagram_iff_isFlatOverAtGeometricPoint`. -/
theorem isFlatOverAtOnChartDiagram_iff_mem_flatLocus (f : X ⟶ Y)
    (Fm : Modules.{u, u} B S hS X.1 X.2) [Fm.IsQuasicoherentOnSite]
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) (u : etaleChartScheme B S hS d.U) :
    IsFlatOverAtOnChartDiagram B S hS X.2 Fm d u ↔
      pointOfEtaleChart B S hS d.U u ∈ flatLocus B S hS X.2 f.hom Fm := by
  obtain ⟨xbar, hxbar⟩ :=
    exists_geometricRepresentative B S hS X.1 (pointOfEtaleChart B S hS d.U u)
  have hcp : ChartPoint B S hS d.U.obj.left d.U.obj.hom u xbar.image := by
    rw [hxbar]
    exact chartPoint_pointOfEtaleChart B S hS d.U u
  refine ⟨fun hu => ⟨d, u, rfl, hu⟩, ?_⟩
  rintro ⟨d', u', hd', hu'⟩
  have hcp' : ChartPoint B S hS d'.U.obj.left d'.U.obj.hom u' xbar.image := by
    rw [hxbar, ← hd']
    exact chartPoint_pointOfEtaleChart B S hS d'.U u'
  refine (isFlatOverAtOnChartDiagram_iff_of_chartPoint B S hS f Fm xbar d u hcp).2 ?_
  exact (isFlatOverAtOnChartDiagram_iff_of_chartPoint B S hS f Fm xbar d' u' hcp').1 hu'

end AlgebraicGeometry.Space

end
