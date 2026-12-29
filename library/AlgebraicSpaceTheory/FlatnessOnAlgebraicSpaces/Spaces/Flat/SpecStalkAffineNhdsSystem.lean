/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/SpecStalkAffineNhdsSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: corrected; reduced to the declarations that this library needs; names of modules.
It was changed by Pat Lank in 2026; results/AXIOMMATH_EDITS.md lists the changes.
-/
module

public import SchemeTheory.LimitsOfSchemes.StalkAffineNhdsLimit.Basic
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.RelativeLocalCriteria
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.AlgebraicGeometry.Pullbacks
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociatedFieldExtension
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.PullbackOpen
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.FlatPullback
public import SchemeTheory.MoreOnMorphisms.NowhereDenseFibres.FibrePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.RelativeWeakAssassin
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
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
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPointEtaleLift
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackQuasicoherentFromChartDiagrams
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Mathlib.AlgebraicGeometry.Group.Affine
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Quot.CurvesPlusStrictlyFull
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FlatFieldCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Mathlib.Data.List.TFAE
public import Preliminaries.CommutativeAlgebra.Category.CommAlgCat.FilteredColimits
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselizationColimit
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyInjective
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.Annihilator.FlatBaseChange
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.WeaklyAssociated
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.ContainmentConstructible
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.AffineLimitExistence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibre
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import SchemeTheory.MoreOnFlatness.EssentialFinitePresentation
public import SchemeTheory.MoreOnFlatness.WeaklyAssociatedTensorPullback
public import Mathlib
public import Preliminaries.CommutativeAlgebra.MittagLeffler.Projective
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ExteriorRank
public import Preliminaries.CommutativeAlgebra.Matrix.DeterminantalRank.ComplexRank
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.LinearAlgebra.ExteriorPower.Basis
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Algebra.Order.Star.Int
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.PiTensorProduct
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ENatToNat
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
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Functoriality
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.Functions
public import Preliminaries.CommutativeAlgebra.UniversallyExact
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatFibre
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import SchemeTheory.Divisors.MorphismWeaklyAssociated.Pushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedAffinePushforwardQuasicoherent
public import SchemeTheory.Descent.AssociatedModule.SmallEtalePushforwardRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedPushforwardQuasicoherent
public import SchemeTheory.Divisors.RelativeWeakAssassin.FinitePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.IntegralFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedEtaleLocal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.RelativelyPureModules
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperClosedImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.OpenEnlargement
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DirectedComapNhds
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.PointTopology
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Properties
public import SchemeTheory.LimitsOfSchemes.CofilteredLimits.Basic
public import Mathlib.CategoryTheory.Filtered.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Basic
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.AffineHomEtaleDescent
public import SchemeTheory.Descent.SchemeProperty.ReducedSmoothLocal
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FinitenessConditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedFactorThroughClosedSubspace
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.AffineChartSystem
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspaceDescent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasiCompactFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.PurityAffineLocalBase

/-!
# `Spec 𝒪_{V, v}` as a limit of affine open neighbourhoods inside the site

`AlgebraicGeometry.Space.SpecStalkAffineLimitPresentation` is the input carried by the ascent of
purity of
`StacksFrontier/AlgebraicGeometry/Spaces/Flat/PurityAscentSpecStalk.lean`: every impurity diagram
whose test scheme is `Spec 𝒪_{V, v}` admits a presentation of that test scheme as a cofiltered
limit of affine schemes over `Y`, quasi-finite at the points below the closed point. This file
builds that presentation out of the source's own system — the affine open neighbourhoods of `v`
in `V` — and isolates exactly what is left over.

## The system

For a scheme `V` of the site and a point `v` of it, the affine open neighbourhoods of `v` form a
cofiltered category and `Spec 𝒪_{V, v}` is their inverse limit in schemes; that is
`AlgebraicGeometry.isLimitSpecStalkCone`, proved from `𝒪_{V, v} = colim_U 𝒪(U)` and the fact
that `Spec`, being right adjoint to global sections, turns that colimit of rings into a limit of
spectra. Each such `U` is an open subscheme of `V`, hence small enough to be an object of the
site (`AlgebraicGeometry.Space.contains_coe_opens`), affine, and étale over `Y` as soon as
`V ⟶ Y` is, being an open immersion followed by `V ⟶ Y`.

What this file adds to the scheme-level limit is that the same cone is a limit *in the site*, in
the presheaf-level form the limit descent of impurities consumes:

* `AlgebraicGeometry.Space.affineNhdsStageFunctor` is the system, read in the big fppf category
  over `S`;
* `AlgebraicGeometry.Space.exists_unique_hom_specStalk` identifies the morphisms of the site into
  `Spec 𝒪_{V, v}` with the compatible families of morphisms into the stages, and
  `AlgebraicGeometry.Space.exists_unique_presheafHom_specStalk` promotes that to the universal
  property against an arbitrary presheaf, which is the `isLimit` field of
  `AlgebraicGeometry.Space.AffineLimitPresentation`.

## The cardinality clause, and how it is discharged

`AlgebraicGeometry.Space.AffineLimitPresentation` asks of its index category not only that it be
cofiltered but that it satisfy `AlgebraicGeometry.Space.SiteLimitBound`, which keeps the limits
the descent argument forms inside the size-bounded site. That clause offers two incomparable
packages, and the system of affine open neighbourhoods satisfies the second one.

It does *not* satisfy the first, the source's own bookkeeping `#J < B.cutoff.ord.cof` and
`∀ i j, #(i ⟶ j) < B.cutoff.ord.cof`. The second half is a formality for a thin index category;
the first half is not. The affine open neighbourhoods of a point of a scheme of the site are
bounded by `V.size` and so by `B.cutoff` — but *not* by its cofinality, and on the cutoff that
`AlgebraicGeometry.exists_schemeBelow_countable_limits_colimits` produces the cofinality is `ℵ₁`, so
that half asks for a countable system. Nor would restricting to a subsystem help: `Spec 𝒪_{V, v}` is
the spectrum of a local ring and so has no open neighbourhood of its closed point but itself, so any
`AffineLimitPresentation` of the diagram with that test scheme and stages quasi-finite over `Y`
yields a family of `#J`-many affine opens of `V` which is a neighbourhood basis at `v`, and for
`V` the affine plane over an uncountable field and `v` its generic point no countable such family
exists. `AlgebraicGeometry.Space.HasSmallAffineNhdsBasis` names that half of the clause for `v`,
and the forms below carrying it are kept for a caller who has it from elsewhere — a point with a
finite neighbourhood basis, say.

What the system of affine open neighbourhoods does satisfy is the cofinality-free package, on all
three counts and for reasons that have nothing to do with purity or with the module:

* the affine open neighbourhoods of `v` inject into the affine opens of `V`, which
  `AlgebraicGeometry.Scheme.size` bounds, so there are fewer of them than the cutoff
  (`AlgebraicGeometry.Space.mk_affineOpenNhds_lt_cutoff`);
* the system is a partial order, so the single cardinal `ℵ₀` bounds all its Hom-sets
  (`AlgebraicGeometry.Space.mk_hom_fullSubcategory_affineOpenNhds_le_aleph0`);
* its transition morphisms are inclusions of open subschemes of `V`, hence monomorphisms
  (`AlgebraicGeometry.Space.mono_yoneda_map_affineNhdsStageFunctor_map`).

So `AlgebraicGeometry.Space.specStalkAffineLimitPresentation_of_isEtale` discharges the carried
input of the ascent for an étale chart with nothing else granted. The same gap in the *source's*
bookkeeping is recorded, for the index sets of Stacks 07SF, in the notes of
`StacksFrontier/AlgebraicGeometry/Spaces/NoetherianApproximationFromPresentation.lean` and
`library/AlgebraicSpaceTheory/AlgebraicSpaces/Spaces/SiteGluing.lean`; the trade made here is the
same one
`AlgebraicGeometry.BigFppfSite.contains_glueData_glued_of_le_power` makes there.

## Main results

* the ascent and the assassin containment of
  `StacksFrontier/AlgebraicGeometry/Spaces/Flat/PurityAscentSpecStalk.lean`, with the limit
  presentation replaced by those two hypotheses, as
  `AlgebraicGeometry.Space.exists_specializes_fibre_of_isPureAbove_of_isEtale` and
  `Space.relativeWeaklyAssociatedPoints_subset_range_specStalkBaseChange_of_isEtale`

## Implementation notes

Two transparency problems shape the proofs below, and both are worth naming because the
obvious phrasings fail on them silently.

First, as in `library/SchemeTheory/LimitsOfSchemes/StalkAffineNhdsLimit/Basic.lean`, the coercion
out of
`TopologicalSpace.OpenNhds` is not type-correct at the transparency `rw` matches at. Every
step that rewrites is therefore stated over an explicit `U : V.Opens`, and the statements over
`AlgebraicGeometry.AffineOpenNhds` are obtained from those by application only.

Second, the stages are built with `AlgebraicGeometry.BigFppfOver.mk` rather than with
`AlgebraicGeometry.Space.openSubobject`, so that both the underlying scheme of a stage and its
structure morphism to `S` hold by `rfl`; and their morphisms are built with
`AlgebraicGeometry.Space.siteHomMk` rather than with a `Full` functor's `preimage`, whose
`map_preimage` is not `rfl`. That is what lets the scheme-level identities be transported by
`AlgebraicGeometry.Space.hom_ext_toScheme` applied to a bare term.

## References

* [Stacks Project, Tag 0CVB](https://stacks.math.columbia.edu/tag/0CVB)
* [Stacks Project, Tag 0CV9](https://stacks.math.columbia.edu/tag/0CV9)
* [Stacks Project, Tag 0CW3](https://stacks.math.columbia.edu/tag/0CW3)
* [Stacks Project, Tag 0BPA](https://stacks.math.columbia.edu/tag/0BPA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Cardinal

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Morphisms of the site from morphisms of schemes over `S` -/

/-- A morphism of schemes over `S` between the schemes underlying two objects of the big fppf
category over `S`, read as a morphism of that category. This is
`AlgebraicGeometry.BigFppfOver.homMk` with the target an arbitrary object rather than one
presented as `AlgebraicGeometry.BigFppfOver.mk`. -/
def siteHomMk {T₁ T₂ : BigFppfOver B S hS}
    (h : (BigFppfOver.toScheme B S hS).obj T₁ ⟶ (BigFppfOver.toScheme B S hS).obj T₂)
    (w : h ≫ B.inclusion.map T₂.hom = B.inclusion.map T₁.hom) : T₁ ⟶ T₂ :=
  Over.homMk (ObjectProperty.homMk h) (by apply ObjectProperty.hom_ext; exact w)

/-- The morphism of schemes underlying `AlgebraicGeometry.Space.siteHomMk` is the given one. -/
theorem toScheme_map_siteHomMk {T₁ T₂ : BigFppfOver B S hS}
    (h : (BigFppfOver.toScheme B S hS).obj T₁ ⟶ (BigFppfOver.toScheme B S hS).obj T₂)
    (w : h ≫ B.inclusion.map T₂.hom = B.inclusion.map T₁.hom) :
    (BigFppfOver.toScheme B S hS).map (siteHomMk B S hS h w) = h := rfl

/-- Two morphisms of the big fppf category over `S` with the same underlying morphism of schemes
are equal; this is `AlgebraicGeometry.BigFppfOver.map_toScheme_injective` in the shape a proof
obligation takes. -/
theorem hom_ext_toScheme {T T' : BigFppfOver B S hS} {f g : T ⟶ T'}
    (h : (BigFppfOver.toScheme B S hS).map f = (BigFppfOver.toScheme B S hS).map g) : f = g :=
  BigFppfOver.map_toScheme_injective B S hS h

end Space

/-! ### Open subschemes of `V` as stages over `S` -/

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The presentation -/

section Presentation

attribute [local instance] pointTopology

/-- Pullbacks of presheaves on the big fppf site (instance search times out without this
shortcut). -/
local instance (priority := high) hasPullback_presheaf_SpecStalkAffineNhdsSystem
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

end Presentation

end Space

end AlgebraicGeometry

end
