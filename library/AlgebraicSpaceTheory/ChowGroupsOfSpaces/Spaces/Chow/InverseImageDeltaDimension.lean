/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/InverseImageDeltaDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.WithBotTop
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import Preliminaries.Topology.Dimension.Catenary
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import Preliminaries.Topology.Dimension.DimensionFunction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.Decent.IntegralClosedSubspaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableImpliesFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.EtalePullbackComponents
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.FlatPullback
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Preliminaries.Topology.Dimension.CatenaryAdditive
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Noetherian.CatenaryOpenCovering
public import Preliminaries.SetTheory.FiniteType
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresSchemes
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactPointsFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelativeDimensionFunction
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FibreDimension
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage

/-!
# The δ-dimension of an inverse image

In Situation 0EDT let `X/B` and `Y/B` be good and let `f : X ⟶ Y` be a morphism over the base
of relative dimension `r`. Along `f` the δ-dimension of a closed set of points grows by at most
`r`: the induced dimension function at a point `u` of `X` is the one at `f u` plus the
transcendence degree of `u` over `f u`, and that degree is bounded by the relative dimension.

This bounds the δ-dimension of the two inverse images occurring in Stacks 0EPB. For a closed
subspace `Z ⊆ Y` with `dim_δ(Z) ≤ k` the scheme-theoretic inverse image satisfies
`dim_δ(f^{-1}(Z)) ≤ k + r`, and for a coherent `𝒪_Y`-module `F` whose support has
`dim_δ ≤ k` the support of the pullback `f^*F` satisfies `dim_δ(Supp(f^*F)) ≤ k + r`.

## Main results

* `AlgebraicGeometry.Space.transcendenceDegreeAt_le_of_hasRelativeDimensionAt`: the
  transcendence degree of a point over its image is at most the relative dimension there.
* `AlgebraicGeometry.Space.exists_hasFiberLocalRingDimension`: every point of the source of a
  morphism of algebraic spaces has a dimension of the local ring of its fibre there.

## Implementation notes

The characterization of the bound `dim_δ(T) ≤ k` by the pointwise bound is what both parts
reduce to. The δ-dimension of Stacks 0EDX is the supremum of the induced dimension function
over the generic points of the irreducible components of `T`, so the bound at every point of
`T` is formally stronger; the two agree because every point of `T` is a specialization of the
generic point of some component and the induced dimension function drops along a nontrivial
specialization, which is `AlgebraicGeometry.Space.lt_inducedDimensionValue_of_specializes`.

The growth bound is the pointwise formula of Stacks 0EDN on both sides, together with the
additivity of the transcendence degree along a composite, part (3) of Stacks 04NR. The
transcendence degree at a point is bounded by the relative dimension there because by
Stacks 04NQ the latter is the former plus the dimension of the local ring of the fibre; that
dimension is a value of `ringKrullDim` on a nonzero local ring, hence exists in `ℕ∞`, which is
`AlgebraicGeometry.Space.exists_hasFiberLocalRingDimension`.

Flatness of `f` is not used: the source assumes `f` flat of relative dimension `r`, and the
hypothesis is retained so that the statements are the ones of Stacks 0EPB, but the inequality
holds for any morphism of relative dimension `r`. Flatness is what upgrades the inequality to
the equality of Stacks 0EP5, which is not formed here.

For the support of a pullback only the containment `Supp(f^*F) ⊆ |f|^{-1} Supp(F)` is needed,
and that is `AlgebraicGeometry.Space.supportOfSheaf_modulePullback_subset`; the equality of
Stacks 07TZ, part (3), is not required. The containment and the closedness of the support ask
for `F` to be of finite type on the small étale site, which a coherent module is by
`AlgebraicGeometry.Space.isFiniteTypeOnSite_of_isCoherentOnSite`; that lemma is stated for
modules whose coefficient universe is the universe of the site, so the support bound is stated
there too. Only the coherence-on-the-site half of Stacks 07UA is asked for, which is the half
that is used; `AlgebraicGeometry.Space.IsCoherent` extends it, so a coherent module satisfies
the hypothesis by instance resolution.

**The cycle identities of Stacks 0EPB are proved elsewhere.** The two bounds below are the
dimension clauses of the two parts; the full statements, each dimension bound together with its
cycle identity, are `AlgebraicGeometry.Space.flatPullback_closedSubspaceCycle_preimage` and
`AlgebraicGeometry.Space.flatPullback_associatedCycle_modulePullback` in
`StacksFrontier.AlgebraicGeometry.Spaces.Chow.FlatPullbackAssociatedCycle`, which carry the tag.

## References

* [Stacks Project, Tag 0EPB](https://stacks.math.columbia.edu/tag/0EPB)
* [Stacks Project, Tag 0EDN](https://stacks.math.columbia.edu/tag/0EDN)
* [Stacks Project, Tag 0EDT](https://stacks.math.columbia.edu/tag/0EDT)
* [Stacks Project, Tag 0EDX](https://stacks.math.columbia.edu/tag/0EDX)
* [Stacks Project, Tag 04NQ](https://stacks.math.columbia.edu/tag/04NQ)
* [Stacks Project, Tag 04NR](https://stacks.math.columbia.edu/tag/04NR)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 083Q](https://stacks.math.columbia.edu/tag/083Q)
* [Stacks Project, Tag 0EP5](https://stacks.math.columbia.edu/tag/0EP5)
* [Stacks Project, Tag 0EP8](https://stacks.math.columbia.edu/tag/0EP8)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The local ring of the fibre of a morphism of germs of schemes at its distinguished point has
*some* Krull dimension in `ℕ∞`: a representative of the germ exhibits that local ring, which is
nonzero, so its `ringKrullDim` is not `⊥`. -/
private theorem exists_germHasFiberLocalRingDimension {X Y : GermOfScheme.{u}}
    (f : MorphismOfGerms X Y) : ∃ d : ℕ∞, HasFiberLocalRingDimension d f := by
  obtain ⟨g, hg⟩ := MorphismOfGerms.exists_rep f
  have hne : ringKrullDim ((g.hom.fiber (g.hom ⟨X.point, g.mem_source⟩)).presheaf.stalk
      (g.hom.asFiber ⟨X.point, g.mem_source⟩)) ≠ ⊥ := fun hbot => by
    simpa [hbot] using ringKrullDim_nonneg_of_nontrivial
      (R := (g.hom.fiber (g.hom ⟨X.point, g.mem_source⟩)).presheaf.stalk
        (g.hom.asFiber ⟨X.point, g.mem_source⟩))
  exact ⟨_, g, hg, (WithBot.coe_unbot _ hne).symm⟩

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Every point of the source of a morphism of algebraic spaces over `S` has a dimension of the
local ring of its fibre there: the invariant of Stacks 04NM is read on one pointed étale chart,
where it is a value of `ringKrullDim` on a nonzero local ring. -/
theorem exists_hasFiberLocalRingDimension (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (x : points B S hS F) :
    ∃ e : ℕ∞, HasFiberLocalRingDimension e B S hS hF hG f x := by
  obtain ⟨c⟩ := exists_etaleChartAtPoint B S hS hF hG f x
  obtain ⟨e, he⟩ := exists_germHasFiberLocalRingDimension
    (MorphismOfGerms.ofSchemeHom ((BigFppfOver.toScheme B S hS).map c.h) (c.sourcePoint B S hS))
  exact ⟨e, (holdsOnEveryEtaleChartAtPoint_iff_of_chart B S hS
    (@_root_.AlgebraicGeometry.HasFiberLocalRingDimension.{u} e)
    (fiberLocalRingDimension_isEtaleLocalOnSourceAndTarget e) f x c).2 he⟩

/-- The transcendence degree of a point over its image under a morphism of algebraic spaces
locally of finite type is at most the relative dimension of the morphism there: by Stacks 04NQ
the relative dimension is the dimension of the local ring of the fibre plus the transcendence
degree. -/
theorem transcendenceDegreeAt_le_of_hasRelativeDimensionAt (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) (hf : IsLocallyOfFiniteType B S hS f)
    (x : points B S hS F) (d t : ℕ∞) (hd : HasRelativeDimensionAt d B S hS f x)
    (ht : HasTranscendenceDegreeAt B S hS f x t) : t ≤ d := by
  obtain ⟨e, he⟩ := exists_hasFiberLocalRingDimension B S hS hF hG f x
  exact relativeDimensionAt_eq_fiberLocalRingDimension_add_transcendenceDegreeAt
    B S hS hF hG f x hf d e t hd he ht ▸ le_add_self

end Space

end AlgebraicGeometry

end
