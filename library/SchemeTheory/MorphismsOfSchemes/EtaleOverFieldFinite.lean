/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.InvertibleQuasicoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.MoreMorphisms.SteinFactorization.NormalBase
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IdealSheafStalk
public import Mathlib.LinearAlgebra.Matrix.Gershgorin
public import Mathlib.NumberTheory.RamificationInertia.Galois
public import Mathlib.RingTheory.DedekindDomain.Different
public import Mathlib.RingTheory.DedekindDomain.PID
public import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
public import Mathlib.RingTheory.RootsOfUnity.CyclotomicUnits
public import Mathlib.RingTheory.Unramified.Dedekind
public import Mathlib.Tactic
public import Preliminaries.CommutativeAlgebra.Blowup.RegularSurfaceBlowup
public import Preliminaries.CommutativeAlgebra.Length.RingEquiv
public import Preliminaries.CommutativeAlgebra.NodalChart.Regularity
public import Preliminaries.CommutativeAlgebra.UnitsNormalProper.Hartogs
public import Preliminaries.ModulesOnSites.Sheaf.FlatIdealTorsionFree
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal
public import Preliminaries.MoreOnAlgebra.Blowup
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinRegularElement
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.RegularLocal
public import Preliminaries.MoreOnAlgebra.SpecialFibre
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.GenusCurve.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ClosedSubschemeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.PullbackStalk
public import SchemeTheory.CohomologyOfSchemes.AmpleCohomologicalCriterion.IdealSubobject
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.GlobalSheafCohomology
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Affine
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjShiftedSectionModule
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceOfModule
public import SchemeTheory.ConstructionsOfSchemes.ProjStalkGlobalSections.TwistTrivialization
public import SchemeTheory.DeRhamCohomology.RegularSequence.GlobalSmulCenter
public import SchemeTheory.Descent.SchemeProperty.Regular
public import SchemeTheory.Divisors.AffineBlowUpComparison
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier
public import SchemeTheory.Divisors.CodimensionOneDivisor.Basic
public import SchemeTheory.Divisors.EffectiveCartier.SumSequence
public import SchemeTheory.Divisors.EffectiveCartier.UFDExtensionInvertibleGlobal
public import SchemeTheory.Divisors.EffectiveCartierStalk.VanishingIdealStalk
public import SchemeTheory.Divisors.ExceptionalProjectiveLine
public import SchemeTheory.Divisors.HartogsExtension.Basic
public import SchemeTheory.Divisors.IdealSheafPullbackComap
public import SchemeTheory.Divisors.IntegralDivisorMultiplicity
public import SchemeTheory.Divisors.ProjectiveSpaceEmbeddingTwist
public import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
public import SchemeTheory.Divisors.RegularImmersion.RelativeSum
public import SchemeTheory.Divisors.Transform.Birational
public import SchemeTheory.EtaleCohomology.Curves.ClosedPointCodimension
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.LimitsOfSchemes.ContractingRationalCurves
public import SchemeTheory.LocalCohomology.LocalCohomology.CoherentPushforwardCriterion
public import SchemeTheory.MoreOnFlatness.Blowup.DominatedByBlowup
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MorphismsOfSchemes.Birational.Dominant
public import SchemeTheory.MorphismsOfSchemes.Birational.IsoOverDenseOpen
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
public import SchemeTheory.MorphismsOfSchemes.ImmersionsAndAffine.SchemeTheoreticImage
public import SchemeTheory.MorphismsOfSchemes.Support.StalkIdeal
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.PointAddition
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ZariskiSheaf
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.DegreeOverField
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Regular
public import SchemeTheory.PropertiesOfSchemes.TensorStalkGenerators
public import SchemeTheory.RelativeCycles.ModuleFamily
public import SchemeTheory.RelativeCycles.ModuleRestriction
public import SchemeTheory.ResolutionOfSurfaces.ImpliedProperties.LocalDomain
public import SchemeTheory.ResolutionOfSurfaces.QuadraticTransformations.PointBlowupChain
public import SchemeTheory.SemistableReduction.Curves.Models.SpecialFiberPrincipal
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.Varieties.Curve.DivisorDegreeTwist
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic
public import SchemeTheory.Varieties.NumericalIntersections.Additivity
public import SchemeTheory.Varieties.ProjectiveSpace.SmoothProjectiveVariety
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic

/-!
# Quasi-compact étale schemes over a field

A quasi-compact scheme étale over a field `k` is a finite disjoint union of spectra of finite
separable field extensions of `k`.  In particular it is affine.  (It is regular by AxiomMath's
`AlgebraicGeometry.isRegular_of_smooth_over_field`.)

## Main results

* `AlgebraicGeometry.exists_finite_iso_coproduct_spectra_of_etale`: the finite decomposition.
* `AlgebraicGeometry.isAffine_of_etale_of_field`: a quasi-compact étale scheme over a field is
  affine.

## References

* [Stacks Project, Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)
-/

public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {U : Scheme.{u}} (f : U ⟶ Spec (.of k)) [Etale f] [CompactSpace U]

include f in
/-- A quasi-compact scheme étale over a field is a finite disjoint union of spectra of finite
separable field extensions ([Stacks, Tag 02GL]; AxiomMath's
`etale_iff_iso_coproduct_spectra_finite_separable`, with the finiteness of the union). -/
theorem exists_finite_iso_coproduct_spectra_of_etale :
    ∃ (I : Type u) (_ : Finite I) (K : I → Type u) (_ : ∀ i, Field (K i))
      (_ : ∀ i, Algebra k (K i)), (∀ i, Module.Finite k (K i)) ∧
        (∀ i, Algebra.IsSeparable k (K i)) ∧ Nonempty (U ≅ ∐ fun i ↦ Spec (.of (K i))) := by
  obtain ⟨I, K, hK, hAlg, hFin, hSep, e, -⟩ :=
    (etale_iff_iso_coproduct_spectra_finite_separable k f).1 inferInstance
  refine ⟨I, ?_, K, hK, hAlg, hFin, hSep, ⟨e⟩⟩
  let h : U ≃ₜ Σ i, Spec (.of (K i)) := e.schemeIsoToHomeo.trans (sigmaMk _).symm
  have : CompactSpace (Σ i, Spec (.of (K i))) := h.compactSpace
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  have hs : Function.Surjective (Sigma.fst : (Σ i, Spec (.of (K i))) → I) :=
    fun i ↦ ⟨⟨i, (inferInstance : Nonempty (Spec (.of (K i)))).some⟩, rfl⟩
  have hc : Continuous (Sigma.fst : (Σ i, Spec (.of (K i))) → I) :=
    continuous_sigma fun _ ↦ continuous_const
  have : CompactSpace I := hs.compactSpace hc
  exact finite_of_compact_of_discrete

include f in
/-- A quasi-compact scheme étale over a field is affine. -/
theorem isAffine_of_etale_of_field : IsAffine U := by
  obtain ⟨I, _, K, _, _, -, -, ⟨e⟩⟩ := exists_finite_iso_coproduct_spectra_of_etale k f
  exact .of_isIso e.hom

end AlgebraicGeometry
