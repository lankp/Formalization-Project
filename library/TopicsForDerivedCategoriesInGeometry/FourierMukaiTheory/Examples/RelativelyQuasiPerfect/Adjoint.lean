/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import TopicsForDerivedCategoriesInGeometry.Perfectness.FibreBounds
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorComparisonIso

/-!
# Non-vacuity of GL26 Theorem 5.18

The hypotheses of [GL26, Theorem 5.18] (`thm:adjoint_dqc_for_f-quasi-perfect`;
`RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor`) on the object `E` hold for `E = 0`
and every morphism `f`.

## Main results

* `nonVacuity_pushTensorQcHomDualizingAdjPullTensor`: non-vacuity of Theorem 5.18.

## Implementation notes

For `f` one can take the identity of the base space over an affine locally Noetherian `S`, a proper
morphism of Noetherian spaces: `setup_hypotheses_satisfiable`.

## References

* GL26, Theorem 5.18 (`thm:adjoint_dqc_for_f-quasi-perfect`).

## Tags

adjunction, quasi-perfect, upper cross functor, dualizing complex, algebraic space
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor AlgebraicGeometry
  AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.RelativelyQuasiPerfect

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open ZeroObject in
/-- **Non-vacuity of Theorem 5.18**: for every morphism `f : Y ⟶ X`, the zero object of `D(Y)` is
`f`-quasi-perfect and pseudo-coherent. -/
theorem nonVacuity_pushTensorQcHomDualizingAdjPullTensor {Y X : AlgebraicSpaces B S
    hS} (f : Y ⟶ X) :
    RelativelyPerfect.IsQuasiPerfect f (0 : D B S hS Y) ∧ AlgebraicSpace.IsPseudoCoherent Y
      (0 : D B S hS Y) :=
  ⟨AlgebraicSpace.isQuasiPerfect_of_isZero f (isZero_zero _),
    AlgebraicSpace.isPseudoCoherent_of_isZero (isZero_zero _)⟩

end DCAG.Examples
