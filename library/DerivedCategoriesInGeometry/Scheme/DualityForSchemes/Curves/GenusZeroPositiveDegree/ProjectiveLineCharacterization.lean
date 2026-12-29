/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusZeroPositiveDegree/ProjectiveLineCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.Degrees.ZeroCycleDegree
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.SimpleRing.Field
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import SchemeTheory.Varieties.ComponentIntersectionDimensionOne.Basic
public import SchemeTheory.MorphismsOfSchemes.HProjectiveProper.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.Varieties.ProjectiveSpaceSections.Preimage
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.CurveLocalRing.EffectiveCartier
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Reduced
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.Curve.SectionDegree
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import SchemeTheory.CohomologyOfSchemes.CohomologyZeroLinear.Basic
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicArtinRees
public import SchemeTheory.PropertiesOfSchemes.NonvanishingPullback.GlobalSections
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio
public import Preliminaries.ModulesOnSites.Sheaf.FiniteTypeKernel
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.AlgebraicCurves.GenusCurve.RiemannRoch
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree
public import SchemeTheory.Varieties.EulerCharTruncation.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.RingTheory.Adjoin.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.Tactic.LinearCombination
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Basic
public import SchemeTheory.AlgebraicCurves.GenusZeroPositiveDegree.PlaneConic
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjNoetherian.Basic
public import Preliminaries.Topology.Dimension.NowhereDense
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison
public import SchemeTheory.CohomologyOfSchemes.SerreComputation
public import SchemeTheory.AlgebraicCurves.PlaneCurveGenus
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.CohomologyOfSheaves.Perfect.ProperFlatFamily.UniversalDirectImage
public import SchemeTheory.Divisors.KoszulRegularSmoothCover
public import SchemeTheory.Divisors.ProjChartKernel.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.Smooth.GeometricallyRegularNormal
public import SchemeTheory.Varieties.Smooth.RegularStalk
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.FreePresentation
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Jacobson.Ring
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.AffineOpenHom
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.Field
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.Defs.Dimension.Zero
public import SchemeTheory.Varieties.Smooth.Regular

/-!
# The characterization of the projective line

[Stacks, Tag 0C6U] lists eight equivalent conditions on a proper curve `X` over a field `k`, the
first being `X ≅ 𝐏¹_k`. This file proves the implications among the conditions that reduce each
of them to "`H⁰(X, 𝒪_X) = k`, genus `0`, and an invertible module of degree `1`", together with
the step from that condition to `X ≅ 𝐏¹_k`.

## Main results

* `AlgebraicGeometry.geometricallyIntegral_and_isGorenstein_of_smooth`: a smooth geometrically
  irreducible scheme over `k` is geometrically integral and Gorenstein.

## References

* [Stacks Project, Tag 0C6U](https://stacks.math.columbia.edu/tag/0C6U)
* [Stacks Project, Tag 0C6P](https://stacks.math.columbia.edu/tag/0C6P)
* [Stacks Project, Tag 04L2](https://stacks.math.columbia.edu/tag/04L2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.SheafOfModules.Invertible (tensorPowerModule)

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **A smooth geometrically irreducible scheme over a field is geometrically integral and
Gorenstein.** Smoothness gives geometric reducedness ([Stacks, Tag 056T]) and regularity
([Stacks, Tag 056S]), and a regular scheme is Gorenstein ([Stacks, Tag 0DWG]). -/
theorem geometricallyIntegral_and_isGorenstein_of_smooth [Smooth f] [GeometricallyIrreducible f] :
    GeometricallyIntegral f ∧ IsGorenstein X := by
  have : GeometricallyReduced f := geometricallyReduced_of_smooth f
  exact ⟨GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f,
    isGorenstein_of_isRegular X (isRegular_of_smooth_over_field f)⟩

/-- **`H⁰(X, 𝒪_X) = k` when the global functions are one-dimensional over `k`.** The structure
map `k → Γ(X, 𝒪_X)` is an injective `k`-linear map between one-dimensional spaces. -/
theorem isIso_globalSections_of_finrank_eq_one
    (h : letI : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
      Module.finrank k Γ(X, ⊤) = 1) :
    IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop) := by
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have : Nontrivial Γ(X, ⊤) := Module.nontrivial_of_finrank_pos (R := k) (by rw [h]; norm_num)
  have hinj : Function.Injective (Algebra.linearMap k Γ(X, ⊤)) :=
    (algebraMap k Γ(X, ⊤)).injective
  have : Module.Finite k Γ(X, ⊤) := Module.finite_of_finrank_eq_succ h
  have hsurj : Function.Surjective (Algebra.linearMap k Γ(X, ⊤)) := by
    have hrange : LinearMap.range (Algebra.linearMap k Γ(X, ⊤)) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hinj, Module.finrank_self, h]
    exact LinearMap.range_eq_top.mp hrange
  exact (ConcreteCategory.isIso_iff_bijective _).mpr ⟨hinj, hsurj⟩

end AlgebraicGeometry

end
