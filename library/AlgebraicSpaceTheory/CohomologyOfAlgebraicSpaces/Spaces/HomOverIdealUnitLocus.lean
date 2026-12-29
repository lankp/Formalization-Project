/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/HomOverIdealUnitLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAbelian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSupportSeparation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingGeneratorOpenSubspace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerModule
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.IdealPowerSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack
public import Preliminaries.Categories.TwoFibreProduct.OverDiagonalBaseChange
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Morphisms out of an ideal-power multiple, restricted to the complement of the ideal

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`, let
`ℐ ⊆ 𝒪_X` be a sheaf of ideals, let `Z = V(ℐ)` be the closed subspace it cuts out and let
`U = X \ Z`.  [Stacks, Tag 07UM] asserts that, for `X` Noetherian, `G` coherent and `F`
quasi-coherent, restriction to `U` is a bijection

`colim_n Hom_{𝒪_X}(ℐⁿ G, F) ⟶ Hom_{𝒪_U}(G|_U, F|_U)`.

This file builds that map, proves the geometric input which makes it exist — over `U` the
inclusion `ℐⁿ G ⟶ G` *is* an isomorphism, because `ℐ` is the whole structure sheaf on every
étale chart of `X` all of whose points lie off `Z` — and proves that it is **injective when `F`
too is coherent**; for `F` merely quasi-coherent, which is what the tag asks, injectivity is
`AlgebraicGeometry.Space.canonicalMapToHomRestrict_injective` of
`library/AlgebraicSpaceTheory/CohomologyOfAlgebraicSpaces/Spaces/CoherentHomColimitInjective.lean`.
The
complement is referred to through the
point set `AlgebraicGeometry.Space.idealUnitLocus` of
`library/AlgebraicSpaceTheory/LimitsOfAlgebraicSpaces/Spaces/IdealZeroLocus.lean`, so that no
construction of the
closed subspace `V(ℐ)` is needed; for a closed subspace `Z` given in advance the point set of
its open complement *is* that unit locus, which is
`AlgebraicGeometry.Space.range_pointsMap_openComplement_subset_idealUnitLocus` below.

Everything is stated for an arbitrary étale morphism `j : Y ⟶ X` of algebraic spaces whose image
misses `Z`, not only for the inclusion of the open complement: the restriction functor used is
`AlgebraicGeometry.Space.etaleModulePullback`, plain reindexing of sections along
postcomposition of charts, and no argument below asks `j` to be an immersion.

## Main definitions

* `AlgebraicGeometry.Space.unitIdealSieve`: the sieve on an étale chart generated by the charts
  over it on which the sheaf of ideals is the whole structure sheaf.

## Main results

* `AlgebraicGeometry.Space.unitIdealSieve_mem_topology`: the charts carrying the unit ideal
  cover every chart all of whose points lie in the unit locus.
* `AlgebraicGeometry.Space.idealSheaf_obj_eq_top_of_range_subset_idealUnitLocus`: **a sheaf of
  ideals is the whole structure sheaf on a chart all of whose points lie in its unit locus.**
  Membership in a sheaf of ideals is local, so this follows from that covering.
* `AlgebraicGeometry.Space.idealPowSubmodule_obj_eq_top_of_range_subset_idealUnitLocus`: on such
  a chart the ideal-power multiple `ℐⁿ G` has all the sections of `G`.

## Implementation notes

The covering in `AlgebraicGeometry.Space.unitIdealSieve_mem_topology` is the family of charts
supplied, one for each point of the chart, by
`AlgebraicGeometry.Space.mem_idealUnitLocus_iff_exists_over`.  Its index type is the set of
points of the chart and so is not bounded by the universe of the schemes; this is why
`AlgebraicGeometry.Space.SmallEtale.ofArrows_mem_topology`, which takes no size bound on the
index type because membership in the small étale precoverage only depends on the presieve the
family generates in schemes, is used rather than
`AlgebraicGeometry.Space.SmallEtale.IsCovering` directly.  Joint surjectivity of the family on
the points of the underlying *scheme* of the chart is read off the identification
`AlgebraicGeometry.Space.pointsToScheme` of the points of a represented presheaf with the points
of the representing scheme.

That the inclusion becomes an isomorphism is checked on sections: over a chart of `Y` the
restriction of `ℐⁿ G ⟶ G` along `j` is, on the nose, the inclusion of the sections of `ℐⁿ G`
over the composite chart of `X`, and those are all of the sections of `G` there.  Bijectivity on
sections is turned into invertibility through the abelian structure of
`CategoryTheory.PresheafOfModules`, which instance search does find — unlike the one on
`AlgebraicGeometry.Space.Modules` — together with the fact that the forgetful functor from
sheaves of modules to presheaves of modules reflects isomorphisms.  The module universe is
pinned to the universe `u` of the schemes from that point on only because
`AlgebraicGeometry.Space.Modules` is written at `Modules.{u, u}` by its consumers; the two
`obj = ⊤` statements above are at a free module universe.

## The injectivity argument

Injectivity needs no étale descent, and in particular none of the scheme case: it is the
argument of [Stacks, Tag 07UK].  Factor `φ : ℐⁿ G ⟶ F` as `ℐⁿ G ⟶ Q ⟶ F`, where `Q` is the
quotient of `ℐⁿ G` by the sectionwise kernel of `φ`.  That kernel is the categorical one, by
`AlgebraicGeometry.Space.homKernelSubmoduleIso`, so `Q` is the cokernel of a map of coherent
modules and hence coherent; and over a chart carrying the unit ideal every section of `ℐⁿ G` is
killed by `φ`, so `Q` has no sections there and its support lies in `V(ℐ)`.  [Stacks, Tag 07UK]
then produces a `k` with `ℐᵏ Q = 0`.  Over a chart a section of `ℐᵏ⁺ⁿ G` becomes, on a covering
sieve, a sum of products of a `k`-fold product of sections of `ℐ` with a section of `ℐⁿ G` — that
covering is
`AlgebraicGeometry.Space.exists_sieve_mem_pow_chartSectionIdeal_smul_top_of_mem_idealPowSubmodule`
— and each such product dies on the way to `Q`, so the composite into `Q` vanishes on that sieve
and hence vanishes.

Several steps are cut into their own private lemmas rather than inlined, because the kernel does
not typecheck the assembled proof within its step limit: in particular a `show` that unfolds the
composition of two morphisms of modules on sections is replaced by the `rfl` lemma
`modulesComp_val_app_apply`, stated at variable modules, and the transport along the equality of
two sections of `ℐⁿ G` is performed with `congrArg` rather than `rw`, so that no motive over these
types is ever built.

## What is not proved

**Surjectivity** of the canonical map is **not** proved here, and neither is the tag's "in
particular" display.  No hypothesis standing in for either is introduced: a hypothesis asserting
the conclusion over every chart would be the assertion itself.

Both are proved elsewhere in the tree, so nothing about [Stacks, Tag 07UM] is outstanding.
Surjectivity is `AlgebraicGeometry.Space.canonicalMapToHomRestrict_surjective` of
`CohomologyOfAlgebraicSpaces/Spaces/CoherentHomColimitChartDescent.lean`, which runs the
source's argument — an affine surjective étale `W → X` with `W` and `R = W ×_X W` Noetherian
schemes, Cohomology of Schemes, Lemma [Stacks, Tag 01YB] over each, and descent — through the
chart transport of
`CohomologyOfAlgebraicSpaces/Spaces/CoherentHomColimitChartTransport.lean`, with the exponent
of the ideal raised until the two relocalizations to the kernel pair agree.  The "in particular"
display is `AlgebraicGeometry.Space.canonicalMapToSections_bijective`.  Both clauses and both
displays are assembled, at the tag's own hypotheses, in
`StacksFrontier/AlgebraicGeometry/Spaces/CoherentHomColimitBijective.lean`, which is where the tag's
covering set sits.

## References

* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
* [Stacks Project, Tag 01YB](https://stacks.math.columbia.edu/tag/01YB)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 07UC](https://stacks.math.columbia.edu/tag/07UC)
* [Stacks Project, Tag 07UK](https://stacks.math.columbia.edu/tag/07UK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-! ### Charts on which a sheaf of ideals is the whole structure sheaf -/

/-- The sieve on an étale chart `W` of `X` consisting of the arrows out of the charts on which
the sheaf of ideals `ℐ` is the whole structure sheaf. -/
def unitIdealSieve (I : IdealSheaves B S hS X.1 X.2) (W : SmallEtale B S hS X.1) : Sieve W where
  arrows Y _ := I.obj (op Y) = ⊤
  downward_closed := fun {_ Z} {_} h g =>
    SheafOfModules.Submodule.unit_obj_eq_top_of_map I (Y := op Z) g.op h

/-- The charts on which a sheaf of ideals is the whole structure sheaf cover every chart all of
whose points lie in the unit locus.

For each point of the chart `AlgebraicGeometry.Space.mem_idealUnitLocus_iff_exists_over` supplies
a chart over it on which the sheaf of ideals is the whole structure sheaf and whose image
contains that point; the resulting family is jointly surjective on the points of the underlying
scheme of the chart, hence an étale covering family of schemes. -/
theorem unitIdealSieve_mem_topology (I : IdealSheaves B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1)
    (hW : Set.range (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ⊆
      idealUnitLocus B S hS X I) :
    unitIdealSieve B S hS X I W ∈ SmallEtale.topology B S hS X.1 W := by
  classical
  have hex : ∀ w : points B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)),
      ∃ (V : SmallEtale B S hS X.1) (g : V ⟶ W), I.obj (op V) = ⊤ ∧
        w ∈ Set.range (pointsMap B S hS
          (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V))
          (yoneda.map ((SmallEtale.toOver B S hS X.1).map g))) := fun w =>
    (mem_idealUnitLocus_iff_exists_over B S hS X I W w).1 (hW ⟨w, rfl⟩)
  choose V g hVtop hVsurj using hex
  have hpre : Presieve.ofArrows
      (fun w ↦ (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj (V w)))
      (fun w ↦ (BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS X.1).map (g w))) ∈
      Scheme.etalePrecoverage.coverings
        ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W)) := by
    refine Scheme.ofArrows_mem_etalePrecoverage_iff.2
      ⟨fun x ↦ ?_, fun w ↦ etale_toScheme_toOver_map B S hS X.1 (g w)⟩
    obtain ⟨w, hw⟩ := surjective_pointsToScheme B S hS
      ((SmallEtale.toOver B S hS X.1).obj W) x
    obtain ⟨p, hp⟩ := hVsurj w
    refine ⟨w, pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj (V w)) p, ?_⟩
    rw [← pointsToScheme_pointsMap_yoneda, hp, hw]
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (SmallEtale.ofArrows_mem_topology B S hS X.1 V g hpre)
  rintro Z k ⟨C, t, p, ⟨w⟩, -⟩
  exact SheafOfModules.Submodule.unit_obj_eq_top_of_map I t.op (hVtop w)

/-- **A sheaf of ideals is the whole structure sheaf on a chart all of whose points lie in its
unit locus.**  Membership in a sheaf of ideals is local, and the charts carrying the unit ideal
cover such a chart. -/
theorem idealSheaf_obj_eq_top_of_range_subset_idealUnitLocus
    (I : IdealSheaves B S hS X.1 X.2) (W : SmallEtale B S hS X.1)
    (hW : Set.range (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ⊆
      idealUnitLocus B S hS X I) :
    I.obj (op W) = ⊤ := by
  refine eq_top_iff.2 fun z _ ↦ I.isSheaf z ?_
  refine (SmallEtale.topology B S hS X.1).superset_covering ?_
    (unitIdealSieve_mem_topology B S hS X I W hW)
  intro Y k hk
  have hk' : I.obj (op Y) = ⊤ := hk
  change _ ∈ I.obj (op Y)
  rw [hk']
  exact Submodule.mem_top

/-- The `n`-th power of the ideal of sections times all the sections of `M` lies in the sections
of the ideal-power multiple `ℐⁿ M`. -/
private theorem pow_ringSectionIdeal_smul_top_le
    (I : IdealSheaves B S hS X.1 X.2) (n : ℕ) (M : Modules.{u, m} B S hS X.1 X.2)
    (W : (smallEtaleRingedSite B S hS X.1 X.2).Cᵒᵖ) :
    DCAG.Sites.ringSectionIdeal I W ^ n • (⊤ : Submodule _ (M.val.obj W)) ≤
      (idealPowSubmodule I n M).obj W := by
  have h := DCAG.Sites.pow_smul_le_idealPowSmul I n (⊤ : M.Submodule) W
  rwa [show ((⊤ : M.Submodule).obj W) = (⊤ : Submodule _ (M.val.obj W)) from
    SetLike.ext fun z => ⟨fun _ => Submodule.mem_top,
      fun _ => DCAG.SheafOfModules.mem_top_obj z⟩] at h

/-- **The ideal-power multiple `ℐⁿ M` is all of `M` on a chart all of whose points lie in the
unit locus of `ℐ`.**  The unit section lies in `ℐ(W)ⁿ` there. -/
theorem idealPowSubmodule_obj_eq_top_of_range_subset_idealUnitLocus
    (I : IdealSheaves B S hS X.1 X.2) (n : ℕ) (M : Modules.{u, m} B S hS X.1 X.2)
    (W : SmallEtale B S hS X.1)
    (hW : Set.range (pointsMap B S hS
        (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj W)) W.1.hom) ⊆
      idealUnitLocus B S hS X I) :
    (idealPowSubmodule I n M).obj (op W) = ⊤ := by
  have h1 : DCAG.Sites.ringSectionIdeal I (op W) = ⊤ :=
    idealSheaf_obj_eq_top_of_range_subset_idealUnitLocus B S hS X I W hW
  have h2 := pow_ringSectionIdeal_smul_top_le B S hS X I n M (op W)
  rw [h1, Ideal.top_pow, Submodule.top_smul] at h2
  exact eq_top_iff.2 h2

end AlgebraicGeometry.Space

end
