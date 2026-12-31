/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpaceCoefficient/CoefficientTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkSpellingFunctorBridge
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalkCompositionAssembly
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.AffinePairLocality
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.StructureSheafComparison
public import Preliminaries.Categories.Adjunction.MateOfUnitSquare
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated
public import Preliminaries.CohomologyOfSheaves.DerivedPullbackAlongOpenImmersion
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.BaseChangeMap
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.DerivedAdjunction
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfApproximations
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.PullbackOfQuasiIsomorphisms
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.RestrictionIsPullback
public import Preliminaries.CohomologyOfSheaves.KFlatAndDerivedPullback.StrictlyPerfectIsKFlat
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.DerivedPullback
public import Preliminaries.CohomologyOnSites.DerivedTensor.BoundedAbove
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FinitePresentation
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ExactEquivalence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.InverseSystem.Limits.PseudoCoherent.FiniteFreeLift
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChangeTorAmplitude
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.ConstructionsOfSchemes.ProjRepresentsF1.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistMapsInvertible.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.LimitsOfSchemes.AffineTilde
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.MoreOnMorphisms.Perfect.TorIndependence
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.RelativeAbsolute
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.Schemes.Perfect.BaseChangeStalk
public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence

/-!
# The coefficient twists on projective space

For a commutative ring `R` and `n ≥ 0`, write `p : ℙⁿ_R ⟶ Spec R`. The functor
`M ↦ p^*M~ ⊗ 𝒪(d)` from `R`-modules to `𝒪_{ℙⁿ_R}`-modules is exact and a left adjoint.

-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.Ample

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.Duality.ProjCoeff

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Projective space `ℙⁿ_R = Proj R[T₀, …, Tₙ]`. -/
abbrev P : Scheme.{u} := AlgebraicGeometry.Proj (polyGrading R n)

/-- The twisting sheaf `𝒪(d)` on `ℙⁿ_R`. -/
abbrev O (d : ℤ) : (P R n).Modules := ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d

/-- The twisting sheaf `𝒪(d)` is invertible. -/
instance (d : ℤ) : IsInvertibleModule (P R n) (O R n d) := inferInstance

/-- `p : ℙⁿ_R ⟶ Spec R` is flat, being smooth. -/
instance : Flat (projToSpecCoeff R n) := by
  have := smooth_projToSpecCoeff R n
  infer_instance

end DCAG.Duality.ProjCoeff
