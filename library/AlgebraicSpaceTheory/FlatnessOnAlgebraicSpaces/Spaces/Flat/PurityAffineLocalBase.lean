/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/PurityAffineLocalBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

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
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackId
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.Schemes.Immersion.Monomorphism
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ElementaryEtaleNeighborhood
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreInducing
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsInducingTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.Fibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import SchemeTheory.GroupoidSchemes.OverField.GroupoidOfEquivalenceRelation
public import SchemeTheory.GroupoidSchemes.Stabilizer.FiniteFlatQuotientAffine
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientFromPullback
public import Mathlib.CategoryTheory.EquivalenceRelation
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Over
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Square
public import Mathlib.CategoryTheory.Sites.Sieves.Functoriality
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.KernelPairRelation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationFromQuotient
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.QuotientAlgebraic
public import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleTargetModuleFMapRestriction
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Quot.PicardStackOpenInCoherentStack
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import SchemeTheory.MoreOnMorphisms.RelativeAssassin.FlatFibreSpecialization
public import SchemeTheory.MorphismsOfSchemes.ConstructibleAssociatedPointsLocus
public import SchemeTheory.MoreOnMorphisms.Basic
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleEtaleChartTransport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelativeDimensionFunction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RelationSize

/-!
# Affine local bases for a pre-pure situation

`AlgebraicGeometry.Space.PrePureSituation.IsAffineLocalAt` asks of a situation of Stacks 0CV6
that its base be represented by a scheme of the site isomorphic to the spectrum of a local
ring and that the chosen point be closed for the point topology of Stacks 03BY. Part (2) of
Stacks 0CW3 and the transfer step of Stacks 0CW4 are both stated over such a base; this file
constructs one.

The construction is the base change to the spectrum of a local ring of the base. Concretely,
for a point `v` of a scheme `V` of the site:

* `AlgebraicGeometry.BigFppfOver.specStalk` is `Spec 𝒪_{V, v}` as an object of the big fppf
  site over `S` — it is contained in the site by
  `AlgebraicGeometry.BigFppfSite.contains_of_mono`, because `Spec 𝒪_{V, v} ⟶ V` is a
  preimmersion and hence a monomorphism;
* `AlgebraicGeometry.BigFppfOver.specStalkTo` is the canonical morphism to `V`, realizing
  `AlgebraicGeometry.Scheme.fromSpecStalk` in the site; and
* `AlgebraicGeometry.BigFppfOver.specStalkClosedPoint` is the closed point, which is closed
  for the point topology by
  `AlgebraicGeometry.BigFppfOver.isClosed_singleton_specStalkClosedPoint`.

Feeding this into `AlgebraicGeometry.Space.PointedOver` gives
`AlgebraicGeometry.Space.PrePureSituation.specStalkPointedOver`, a morphism of pointed
algebraic spaces into the base of the situation whose base change is affine local at its
chosen point
(`AlgebraicGeometry.Space.PrePureSituation.isAffineLocalAt_specStalkPointedOver`).

Because the base of a situation of Stacks 0CV6 is an algebraic space it has a scheme atlas,
which is surjective on points by Stacks 03BZ, so the chart `V` and the point `v` above the
chosen point of the base are always available. The existence statement
`AlgebraicGeometry.Space.PrePureSituation.exists_pointedOver_isAffineLocalAt` therefore carries
no hypothesis at all: *every* situation of Stacks 0CV6 admits a pointed base change whose base
is affine local at its chosen point.

## Implementation notes

The local ring produced here is `𝒪_{V, v}` for an étale chart `V` of the base, which is a local
ring of the base in the sense of Stacks 04KG only after passage to a strict henselization.
Nothing here henselizes: `AlgebraicGeometry.Space.PrePureSituation.IsAffineLocalAt` does not
ask for it, and neither does Stacks 0CW3 part (2).

## References

* [Stacks Project, Tag 0CW3](https://stacks.math.columbia.edu/tag/0CW3)
* [Stacks Project, Tag 0CW4](https://stacks.math.columbia.edu/tag/0CW4)
* [Stacks Project, Tag 03BY](https://stacks.math.columbia.edu/tag/03BY)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace BigFppfOver

attribute [local instance] Space.pointTopology

/-- **The spectrum of a stalk of an object of the site is again an object of the site.** -/
theorem contains_spec_stalk (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    B.Contains (Spec (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v)) :=
  B.contains_of_mono (((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v) V.left.property

/-- **`Spec 𝒪_{V, v}` as an object of the big fppf site over `S`**, for a point `v` of a scheme
`V` of the site. It is contained in the site by
`AlgebraicGeometry.BigFppfOver.contains_spec_stalk`, and its structure morphism to `S` is that
of `V` precomposed with `AlgebraicGeometry.Scheme.fromSpecStalk`. -/
noncomputable def specStalk (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) : BigFppfOver B S hS :=
  Over.mk ((B.inclusion.preimage (((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v) :
    B.obj (contains_spec_stalk B S hS V v) ⟶ V.left) ≫ V.hom)

/-- **The canonical morphism `Spec 𝒪_{V, v} ⟶ V` in the big fppf site over `S`.** -/
noncomputable def specStalkTo (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) : specStalk B S hS V v ⟶ V :=
  Over.homMk (B.inclusion.preimage (((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v)) rfl

/-- The underlying morphism of schemes of `AlgebraicGeometry.BigFppfOver.specStalkTo` is
`AlgebraicGeometry.Scheme.fromSpecStalk`. -/
theorem toScheme_map_specStalkTo (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    (BigFppfOver.toScheme B S hS).map (specStalkTo B S hS V v) =
      ((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v :=
  B.inclusion.map_preimage _

/-- **The closed point of `Spec 𝒪_{V, v}`**, as a point of the represented presheaf in the
sense of Stacks 03BY. -/
noncomputable def specStalkClosedPoint (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    Space.points B S hS (yoneda.obj (specStalk B S hS V v)) :=
  (Space.pointsEquivScheme B S hS (specStalk B S hS V v)).symm
    (IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v))

/-- `AlgebraicGeometry.BigFppfOver.specStalkClosedPoint` is the closed point of
`Spec 𝒪_{V, v}` under the comparison bijection of Stacks 03BV. -/
@[simp]
theorem pointsToScheme_specStalkClosedPoint (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    Space.pointsToScheme B S hS (specStalk B S hS V v)
        (specStalkClosedPoint B S hS V v) =
      IsLocalRing.closedPoint (((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) :=
  (Space.pointsEquivScheme B S hS (specStalk B S hS V v)).apply_symm_apply _

/-- The comparison bijection for `V` carries the image of a point of `Spec 𝒪_{V, v}` to the image
of its scheme point under `AlgebraicGeometry.Scheme.fromSpecStalk`. -/
private theorem pointsToScheme_pointsMap_specStalkTo_eq (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V)
    (t : Space.points B S hS (yoneda.obj (specStalk B S hS V v))) :
    Space.pointsToScheme B S hS V (Space.pointsMap B S hS
        (yoneda.obj (specStalk B S hS V v)) (yoneda.map (specStalkTo B S hS V v)) t) =
      ((BigFppfOver.toScheme B S hS).obj V).fromSpecStalk v
        (Space.pointsToScheme B S hS (specStalk B S hS V v) t) := by
  rw [Space.pointsToScheme_pointsMap_yoneda, toScheme_map_specStalkTo]
  rfl

/-- **The closed point of `Spec 𝒪_{V, v}` lies above `v`.** -/
theorem pointsToScheme_pointsMap_specStalkTo (V : BigFppfOver B S hS)
    (v : (BigFppfOver.toScheme B S hS).obj V) :
    Space.pointsToScheme B S hS V (Space.pointsMap B S hS
        (yoneda.obj (specStalk B S hS V v)) (yoneda.map (specStalkTo B S hS V v))
        (specStalkClosedPoint B S hS V v)) = v := by
  rw [pointsToScheme_pointsMap_specStalkTo_eq, pointsToScheme_specStalkClosedPoint]
  exact Scheme.fromSpecStalk_closedPoint

end BigFppfOver

end AlgebraicGeometry

end
