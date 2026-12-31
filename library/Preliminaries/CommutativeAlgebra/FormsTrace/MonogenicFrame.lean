/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/FormsTrace/MonogenicFrame.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.DerivedScalarRestriction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Tor.IndependenceFlatModule
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FiniteOpenFactorizationExistence
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.Discriminant.DualizingModuleCompleteIntersection
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FibreDimensionBound
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizing
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.RelativeDualizingBaseChange
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.TorIndependentBaseChange
public import Mathlib.RingTheory.Coalgebra.IsFrobenius
public import Mathlib.RingTheory.FiniteStability
public import Mathlib.RingTheory.HopfAlgebra.Basic
public import Preliminaries.Categories.CommutingSquares
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Representatives
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLifting
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialQuasiIso
public import Preliminaries.CommutativeAlgebra.Different.Formula.SquarePresentation
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded
public import Preliminaries.CommutativeAlgebra.Flat.MittagLeffler
public import Preliminaries.CommutativeAlgebra.Flat.NonZeroDivisors
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.CommutativeAlgebra.Flat.UniversallyExact
public import Preliminaries.CommutativeAlgebra.GradedAlgebra.VeroneseGrading
public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.CommutativeAlgebra.Henselian.EtaleLifting.IndEtale
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegralClosure.AlmostIntegral
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Preliminaries.CommutativeAlgebra.Kaehler.BaseChange
public import Preliminaries.CommutativeAlgebra.Localization.AtPrimeQuotient
public import Preliminaries.CommutativeAlgebra.Module.Localization.UniversalInjectivity
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.PowerSeries
public import Preliminaries.CommutativeAlgebra.Norm.NonvanishingFibre
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.MvPolynomialFiber
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Defs
public import Preliminaries.CommutativeAlgebra.SheavesOfRings.CotangentComplex
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import Preliminaries.CommutativeAlgebra.Support.Fiber
public import Preliminaries.CommutativeAlgebra.SyntomicBaseChange.Algebra
public import Preliminaries.CommutativeAlgebra.SyntomicLocus.Algebra
public import Preliminaries.CommutativeAlgebra.TensorProduct.BaseRingAddEquiv
public import Preliminaries.CommutativeAlgebra.UniversalHomeomorphism.Examples.GenerationCriteria
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraFunctoriality
public import Preliminaries.ModulesOnSites.QuotientRingSheafRecognition
public import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerPresheafModel
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerProdSheaf
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraDegreeZeroIso
public import Preliminaries.ModulesOnSites.Sheaf.KoszulStalk
public import Preliminaries.ModulesOnSites.Sheaf.QuotientUnitQuasicoherent
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.StalkBaseChangeMate
public import Preliminaries.MoreOnAlgebra.CompleteIntersection
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.Dualizing.DerivedHomothety.DiagonalModelHom
public import Preliminaries.MoreOnAlgebra.Dualizing.TrivialDuality
public import Preliminaries.MoreOnAlgebra.Dualizing.UpperShriek.Defs
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.HomComplex.ProjectiveRHom
public import Preliminaries.MoreOnAlgebra.HomComplex.RHom
public import Preliminaries.MoreOnAlgebra.Homology.ProjectiveDimension.Amplitude
public import Preliminaries.MoreOnAlgebra.KFlat.BaseChange
public import Preliminaries.MoreOnAlgebra.KInjective.ChangeOfRings
public import Preliminaries.MoreOnAlgebra.LocallySpanned
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.Construction
public import Preliminaries.MoreOnAlgebra.Projective.Determinant.ShortExact.ProdDeterminant
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Presentation
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.RelativelyPerfect
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.CochainBaseChange
public import Preliminaries.MoreOnAlgebra.RelativelyPerfect.Criterion
public import Preliminaries.MoreOnAlgebra.RightKanExtension
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import Preliminaries.MoreOnAlgebra.Tor.IndependenceBaseChange
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.TorAmplitude.SingleOfCanonical
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentGradedCoprod
public import Preliminaries.SheavesOfModules.ConormalSheafStalk
public import Preliminaries.SheavesOfModules.Differential
public import Preliminaries.SheavesOfModules.FreeBasis
public import Preliminaries.SheavesOfModules.Generators.LocallyGeneratedPullback
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.SheavesOnSpaces.Category.ModuleCat.Sheaf.PullbackStalkColimit
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.PushforwardAlgStruct
public import Preliminaries.SheavesOnSpaces.ModuleHomGlue.Basic
public import Preliminaries.SheavesOnSpaces.ModulePullbackPseudofunctor.Basic
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import Preliminaries.SitesAndSheaves.Point.OpensPointModuleFiberStalk
public import Preliminaries.Tags.EgaSgaAttribute
public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.AlgebraicAndFormalGeometry.AlgebraizeAffine
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChange.Units
public import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
public import SchemeTheory.ConstructionsOfSchemes.GluedTwistAlgebra.Assemble
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Twist.Comparison
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineTensorGeneral
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.QuadrupleUnique
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjSituation.MorphismSections
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity
public import SchemeTheory.DeRhamCohomology.DeRham.ExteriorPowerPullback
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModule
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModuleFinite
public import SchemeTheory.DiscriminantsAndDifferents.DualizingModulesQuasi.FlatAlgebraBaseChange
public import SchemeTheory.DiscriminantsAndDifferents.FlatOverBase
public import SchemeTheory.DiscriminantsAndDifferents.OpenImmersionOfAway
public import SchemeTheory.DiscriminantsAndDifferents.SelfFactorization
public import SchemeTheory.DiscriminantsAndDifferents.SyntomicFibres
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.RelativeProjFlat.Basic
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaRestrictionSections
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.ExtendScalarsCancel
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import SchemeTheory.MorphismsOfSchemes.Differentials.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Differentials.FormallyUnramified
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.ComparisonSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.MorphismsOfSchemes.Smooth.LocusBaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
public import SchemeTheory.MorphismsOfSchemes.Unramified.FiberCriterion
public import SchemeTheory.PropertiesOfSchemes.ExtendFiniteType.IdealSheafOfHomComap
public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.LocalSections
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Schemes.QuasiCoherent.AffineLocalFree
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence

/-!
# Monogenic algebras are syntomic

## Main results

* `DCAG.FormsTrace.syntomic_adjoinRoot`: `A[X]/(P)` is syntomic over `A` for a monic polynomial `P`.
* `DCAG.FormsTrace.syntomic_of_powerBasis`: an algebra with a power basis is syntomic.

## References

* [Stacks Project, Tag 0FL4](https://stacks.math.columbia.edu/tag/0FL4)
* [Stacks Project, Tag 00SW](https://stacks.math.columbia.edu/tag/00SW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry Polynomial
universe u

namespace DCAG.FormsTrace

section Monogenic

/-- A monic monogenic algebra has a square presentation. -/
theorem exists_presentation_adjoinRoot (A : Type u) [CommRing A] (P : A[X]) :
    ∃ m : ℕ, Nonempty (Algebra.Presentation A (AdjoinRoot P) (Fin m) (Fin m)) := by
  let e : MvPolynomial (Fin 1) A ≃ₐ[A] A[X] := MvPolynomial.uniqueAlgEquiv A (Fin 1)
  refine ⟨1, ⟨(Algebra.Presentation.naive (v := fun _ : Fin 1 ↦ e.symm P)).ofAlgEquiv
    (Ideal.quotientEquivAlg _ (Ideal.span {P}) e ?_)⟩⟩
  rw [Ideal.map_span]
  simp

/-- A finite algebra with a square presentation is a relative global complete intersection. -/
theorem isRelativeGlobalCompleteIntersection_of_presentation (A B : Type u) [CommRing A]
    [CommRing B] [Algebra A B] [Module.Finite A B] {m : ℕ}
    (P : Algebra.Presentation A B (Fin m) (Fin m)) :
    Algebra.IsRelativeGlobalCompleteIntersection A B := by
  refine ⟨m, m, P, ⟨fun p _ _ ↦ ?_⟩⟩
  have : Module.Finite p.ResidueField (p.Fiber B) := inferInstance
  have : IsArtinianRing (p.Fiber B) := IsArtinianRing.of_finite p.ResidueField _
  rw [ringKrullDimZero_iff_ringKrullDim_eq_zero.mp inferInstance]
  simp

/-- `A[x]/(P)` is syntomic over `A` for a monic `P`. -/
theorem syntomic_adjoinRoot (A : Type u) [CommRing A] (P : A[X]) (hP : P.Monic) :
    Algebra.Syntomic A (AdjoinRoot P) := by
  have : Module.Finite A (AdjoinRoot P) := hP.finite_adjoinRoot
  obtain ⟨m, ⟨pres⟩⟩ := exists_presentation_adjoinRoot A P
  have := isRelativeGlobalCompleteIntersection_of_presentation A (AdjoinRoot P) pres
  exact Algebra.Syntomic.of_isRelativeGlobalCompleteIntersection A (AdjoinRoot P)

/-- An algebra with a power basis is syntomic. -/
theorem syntomic_of_powerBasis {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (pb : PowerBasis A B) : Algebra.Syntomic A B := by
  have := syntomic_adjoinRoot A pb.minpolyGen pb.minpolyGen_monic
  refine DCAG.SyntomicLocus.Algebra.Syntomic.of_algEquiv
    (AdjoinRoot.equiv' pb.minpolyGen pb ?_ pb.aeval_minpolyGen)
  rw [← pb.minpolyGen_eq, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]

end Monogenic

end DCAG.FormsTrace
