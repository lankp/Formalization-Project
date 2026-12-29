/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Flat/StrictHenselizationConditionsTwo.lean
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
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.EtaleChartNeighborhood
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
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Flat.StrictHenselizationConditions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsFibreProductResidueIso

/-!
# Conditions (1) and (2) of Stacks 0CVB are equivalent

In Situation 0CV6 let `ȳ` be a geometric point of `Y` lying over `y`. This file proves that
condition (1) of Stacks 0CVB, an impurity of `ℱ` above `y` over the strict henselization
`Y^{sh}` with specialized point the closed point, is equivalent to condition (2), a relative
associated point of `ℱ^{sh}` on `X^{sh} = Y^{sh} ×_Y X` which does not specialize into the closed
fibre. Stacks calls this immediate from the definition of an impurity.

## Main results

* `AlgebraicGeometry.Space.pointsMap_strictHenselizationToSpace_closedPoint`: the closed point of
  `Y^{sh}` lies over `y`.
* `AlgebraicGeometry.Space.hasImpurityOverStrictHenselization_iff_`
  `hasRelativeAssociatedPointAvoidingClosedFibre`: (1) ⟺ (2).

## References

* [Stacks Project, Tag 0CVB](https://stacks.math.columbia.edu/tag/0CVB)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- Pullbacks of presheaves on `BigFppfOver B S hS`, given directly: instance search for them
times out under Lean v4.35.0. -/
local instance (priority := high) hasPullbacks_presheaf_StrictHenselizationConditionsTwo :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_StrictHenselizationConditionsTwo
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  (hasPullbacks_presheaf_StrictHenselizationConditionsTwo (B := B) (S := S) (hS := hS)).has_limit _

/-! ### The closed point of the strict henselization -/

section ClosedPoint

variable {Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hY : IsAlgebraicSpace B S hS Y)
  (ybar : GeometricPoint B S hS Y)

/-- The scheme point underlying the closed point of `Y^{sh}` is the closed point of the spectrum
of the étale local ring. -/
theorem pointsToScheme_strictHenselizationClosedPoint :
    pointsToScheme B S hS (strictHenselizationObj hY ybar)
        (strictHenselizationClosedPoint hY ybar) =
      (show strictHenselizationScheme hY ybar from IsLocalRing.closedPoint _) :=
  pointsToScheme_presheafPoint B S hS _ _ _

/-- The closed point of `Y^{sh}` maps to the point of the chosen chart presented by the lift
of `ȳ`: it is the image of the canonical lift of the chart's geometric point. -/
theorem pointsMap_strictHenselizationToChart_closedPoint :
    pointsMap B S hS (yoneda.obj (strictHenselizationObj hY ybar))
        (yoneda.map (strictHenselizationToChart hY ybar))
        (strictHenselizationClosedPoint hY ybar) =
      (chartFieldValuedPoint (strictHenselizationNbhd hY ybar)).class B S hS
        (yoneda.obj (strictHenselizationNbhd hY ybar).chart.obj.left) := by
  refine injective_pointsToScheme B S hS _ ?_
  have key : strictHenselizationSchemeToChart hY ybar
      (IsLocalRing.closedPoint (AlgebraicGeometry.etaleLocalRing (strictHenselizationSite hY ybar)
        (strictHenselizationChart hY ybar) (contains_strictHenselizationSite hY ybar)
        (strictHenselizationChartPoint hY ybar))) =
      (strictHenselizationChartPoint hY ybar).hom default := by
    rw [← geometricPointToStrictHenselization_base_default, ← Scheme.Hom.comp_apply,
      geometricPointToStrictHenselization_comp]
  rw [pointsToScheme_pointsMap_yoneda, pointsToScheme_strictHenselizationClosedPoint]
  exact key.trans (pointsToScheme_class_eq B S hS (strictHenselizationNbhd hY ybar).chart.obj.left
    (chartFieldValuedPoint (strictHenselizationNbhd hY ybar))
    (default : (strictHenselizationChartPoint hY ybar).source)).symm

/-- **The closed point of `Y^{sh}` lies over `y`** when `ȳ` lies over `y`. -/
theorem pointsMap_strictHenselizationToSpace_closedPoint {y : points B S hS Y}
    (hybar : ybar.LiesOver y) :
    pointsMap B S hS (yoneda.obj (strictHenselizationObj hY ybar))
        (strictHenselizationToSpace hY ybar) (strictHenselizationClosedPoint hY ybar) = y := by
  rw [strictHenselizationToSpace, pointsMap_comp_apply,
    pointsMap_strictHenselizationToChart_closedPoint, chartFieldValuedPoint_pointsMap]
  exact hybar

end ClosedPoint

end AlgebraicGeometry.Space

end
