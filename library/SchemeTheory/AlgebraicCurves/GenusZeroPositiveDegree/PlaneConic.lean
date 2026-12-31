/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusZeroPositiveDegree/PlaneConic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import SchemeTheory.AlgebraicCurves.PlaneCurveGenus
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.AmpleImmersionReduction.Generation
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import SchemeTheory.ConstructionsOfSchemes.Limits.ProjGradedSurjection01N0
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.HomogeneousRescale
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.UnitRescale
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Bijective
public import SchemeTheory.ConstructionsOfSchemes.SegreEmbedding.ProjPoly
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceTwist
public import SchemeTheory.ConstructionsOfSchemes.TwistChartLocality.ChartGamma
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.EmbeddedCharacterization
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.ProjChartKernel.Basic
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.MorphismsOfSchemes.RelativeAmple.VeryAmple
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.MorphismsOfSchemes.StalkwiseGeneration.Ample
public import SchemeTheory.PropertiesOfSchemes.ProjPolyChart.Cover
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Integral schemes have no embedded points

The only associated point of an integral locally Noetherian scheme is its generic point, so such a
scheme has no embedded points.

## Main results

* `AlgebraicGeometry.PlaneConic.hasNoEmbeddedPoints_of_isIntegral`: the statement above.

## References

* [Stacks Project, Tag 0EME](https://stacks.math.columbia.edu/tag/0EME)
-/

@[expose] public noncomputable section

universe u

namespace AlgebraicGeometry.PlaneConic

/-- An integral locally Noetherian scheme has no embedded points. -/
theorem hasNoEmbeddedPoints_of_isIntegral (Y : Scheme.{u}) [IsIntegral Y]
    [IsLocallyNoetherian Y] : HasNoEmbeddedPoints Y := by
  intro x hx
  obtain ⟨hass, hng⟩ := (isEmbeddedPoint_iff_not_genericPoint Y x).mp hx
  have hw : x ∈ DCAG.Divisors.schemeWeaklyAssociatedPoints Y :=
    associatedPoints_subset_weaklyAssociatedPoints _ hass
  rw [weaklyAssociatedPointsOfScheme_eq_genericPoints] at hw
  exact hng ⟨closure {x}, hw, isGenericPoint_closure⟩

end AlgebraicGeometry.PlaneConic

end
