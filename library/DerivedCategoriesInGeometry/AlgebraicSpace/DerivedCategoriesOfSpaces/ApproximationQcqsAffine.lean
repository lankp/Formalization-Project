/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationQcqsAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFiniteTypeQuotient
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedFunctorAmplitudeUnbounded
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqsPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.KoszulDetection
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.UnitLocus
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.OneStep
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.MoreOnAlgebra.TensorComplex.SingleBifunctorTensor
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent

/-!
# Approximation by perfect complexes on an algebraic space with a final affine chart

Let `X` be an algebraic space whose small étale site has a final object with affine underlying
scheme, for instance an affine algebraic space, and let `a₁, …, a_r` be global functions on `X`
whose unit loci cover exactly the complement of a subset `Z ⊆ |X|`. Approximation holds for every
triple `(Z, E, m)` with `E` in `D_QCoh(𝒪_X)` `m`-pseudo-coherent and `Hⁱ(E)` supported on `Z` for
`i ≥ m - r + 1` (Stacks 08HM).
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS}

attribute [local instance] hasProductsOfShape_nat_modules_ringUniverse
  enoughInjectives_modules_ringUniverse isGrothendieckAbelian_modules_ringUniverse

attribute [local instance] etaleModulePullback_additive
  preservesFiniteLimits_etaleModulePullback preservesFiniteColimits_etaleModulePullback

/-! ### Open subspaces of an affine algebraic space as unions of unit loci -/

section UnitLocusPresentation

attribute [local instance] pointTopology

/-- The open subspace attached to a closed subset `T` of `|X|` by Stacks 03BZ has `Tᶜ` as its set
of points. -/
theorem range_pointsMap_openSubspacesOrderIso_symm (T : Set (points B S hS X.1))
    (hT : IsClosed T) :
    Set.range (pointsMap B S hS _
      ((openSubspacesOrderIso B S hS X.1 X.2).symm ⟨Tᶜ, hT.isOpen_compl⟩).1.ι) = Tᶜ := by
  rw [← openSubspacesOrderIso_apply B S hS X.1 X.2, OrderIso.apply_symm_apply]

end UnitLocusPresentation

end AlgebraicGeometry.Space

end
