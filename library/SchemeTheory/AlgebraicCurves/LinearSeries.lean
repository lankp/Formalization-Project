/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/LinearSeries.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; revised, and without the
declarations that this library does not need; docstrings and proofs.
-/
module

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.QuasiAffine
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.FieldTheory.Perfect
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegralRestrict
public import Mathlib.RingTheory.Noetherian.Nilpotent
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.Trace.Defs
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOfSheaves.Homology.StrictlyPerfectRestriction
public import Preliminaries.CohomologyOfSheaves.NormInvertible.Generators
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CohomologyOnSites.Monoidal.ComplexesOfModules
public import Preliminaries.CommutativeAlgebra.Nagata.Finiteness
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.DerivedCategories.AffineMorphismCohomology.AcyclicQuasiIso
public import Preliminaries.DerivedCategories.DerivedFunctorOfAnAcyclicComplex
public import Preliminaries.DerivedCategories.InternalHomComplex
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.SheavesOfModules.AmpleH1Vanishing.Sections
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorInvertible
public import Preliminaries.SheavesOfModules.TensorAndDuals.InternalHom
public import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.ClosedImmersionCohomology.OverField
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.HigherRank.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjectiveCohomology.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperAmpleCohomology.Basic
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceProper
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.ConstructionsOfSchemes.ProjAmple.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistMono.Assembly
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.Divisors.EffectiveCartier.CodimensionOne
public import SchemeTheory.Divisors.FiniteTrivialize.TargetCover
public import SchemeTheory.Divisors.Morphisms.FiniteLocallyFree.Norm
public import SchemeTheory.Divisors.Norm.Basic
public import SchemeTheory.Divisors.NormInvertible.Basic
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.RegularSectionExistence
public import SchemeTheory.Divisors.RegularSectionIntegral
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.Divisors.ZeroSchemeExactSequenceTwist
public import SchemeTheory.LimitsOfSchemes.ProjectiveSpace
public import SchemeTheory.LimitsOfSchemes.TopDegreeFiniteType.Basic
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.HProjective
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAffineNonvanishing.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.FromAmple
public import SchemeTheory.PropertiesOfSchemes.AmplePredicateBridge.Basic
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingAffineIntersection.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.AmpleConsumers
public import SchemeTheory.PropertiesOfSchemes.SectionProduct.Basic
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import SchemeTheory.Varieties.ComponentIntersectionDimensionOne.Basic
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.Curve.SectionDegree
public import SchemeTheory.Varieties.EulerCharAdditivity.TwoOutOfThree
public import SchemeTheory.Varieties.ProjectiveSpaceSections.Preimage

/-!
# Schemes whose only global functions are the constants

If `k ⟶ Γ(X, 𝒪_X)` is an isomorphism for a scheme `X` over a field `k`, then `H⁰(X, 𝒪_X)` is a
one-dimensional vector space over `k`.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_unit_zero_eq_one`: `dim_k H⁰(X, 𝒪_X) = 1`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- If the only global functions on a scheme `X` over a field `k` are the constants, then
`dim_k H⁰(X, 𝒪_X) = 1`. -/
public theorem finrank_cohomologyOverField_unit_zero_eq_one {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k))
    [IsIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)] :
    Module.finrank k (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) 0) = 1 := by
  let : Algebra k Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop).hom.toAlgebra
  have h : Function.Bijective (algebraMap k Γ(X, ⊤)) :=
    ConcreteCategory.bijective_of_isIso ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop)
  rw [finrank_cohomologyOverField_zero_unit_eq_finrank_globalSections,
    ← (AlgEquiv.ofBijective (Algebra.ofId k Γ(X, ⊤)) h).toLinearEquiv.finrank_eq,
    Module.finrank_self]

end AlgebraicGeometry

end
