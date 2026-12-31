/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
import Preliminaries.Topology.Specialization.Lifting
import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
import Preliminaries.MoreOnAlgebra.FiniteTorDimension
import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
import TopicsForDerivedCategoriesInGeometry.Duality.EtaleShriekNatural

/-!
# The upper shriek functor of an étale morphism: the identity

The hypotheses of [GL26b, Lemma 3.2] hold for the identity of the space of an affine, locally
Noetherian scheme.

## Main results

* `DCAG.Examples.nonempty_upperShriek_iso_pullQc_of_isEtale_nonVacuity`: non-vacuity of
  [GL26b, Lemma 3.2] (`lem:upper_shriek_equals_pullback_for_etale`): over an affine locally
  Noetherian base `S`, the identity of the space of `S` is a separated étale morphism of
  Noetherian algebraic spaces with a Nagata compactification, and `𝟙^! ≅ L𝟙^*`.

## References

* [GL26b] Lemma 3.2.
-/

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry
open AlgebraicGeometry.Space
open DCAG.Duality
open DCAG.AlgebraicSpace
open DCAG.IntegralTransform DCAG.RelativelyQuasiPerfect

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

/-- **Non-vacuity of [GL26b, Lemma 3.2]** (`lem:upper_shriek_equals_pullback_for_etale`): over an
affine locally Noetherian base `S`, the identity of the space of `S` is a separated étale morphism
of Noetherian algebraic spaces with a Nagata compactification, and `𝟙^! ≅ L𝟙^*`. -/
theorem nonempty_upperShriek_iso_pullQc_of_isEtale_nonVacuity (B : BigFppfSite.{u})
    (S : Scheme.{u}) (hS : B.Contains S) [IsAffine S]
    [IsLocallyNoetherian S] :
    ∃ (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (c : Compactification (𝟙 (AlgebraicSpace.baseSpace B S hS))),
      IsSeparated B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        _).hom ∧
        IsEtale B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
          _).hom ∧
        Nonempty (upperShriek c hN.1 hN.2.1 ≅ pullQc (𝟙 (AlgebraicSpace.baseSpace B S hS))) := by
  have hN := AlgebraicSpace.isNoetherianSpace_baseSpace B S hS
  have hsep : IsSeparated B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S
    hS ⟶ _).hom :=
    (AlgebraicSpace.isProperHom_id _).1
  have hét : IsEtale B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
    _).hom :=
    isEtale_of_isOpenImmersion B S hS (isOpenImmersion_of_isIso B S hS _)
  exact ⟨hN, Compactification.ofProper _ (AlgebraicSpace.isProperHom_id _), hsep, hét,
    nonempty_upperShriek_iso_pullQc_of_isEtale hN hN hsep hét _⟩

end DCAG.Examples
