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
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import Preliminaries.SitesAndSheaves.DenseSubsiteSheafifySections
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
import TopicsForDerivedCategoriesInGeometry.Duality.FlatPerfectBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Duality.BaseChange

/-!
# Flat base change of `(-)^×` for the identity of the base

Over an affine, locally Noetherian base `S`, the square of identities of the space `h_S` satisfies
the hypotheses of flat base change for `(-)^×` in the second part of [GL26, Lemma 2.23], case (1).

## Main results

* `DCAG.Examples.exists_isPullback_isPerfect_baseSpace`

## References

* [GL26, Lemma 2.23]
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.Duality

namespace DCAG.Examples

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

/-- **The square of identities of the base**: over an affine, locally Noetherian base `S`, the
square of identities of `h_S` over the flat morphism `v = h(𝟙_S)` is cartesian, `g = 𝟙_{h_S}` is
proper and `f = 𝟙_{h_S}` is perfect, and the base change map `Lu^*g^×E ⟶ f^×Lv^*E` is an isomorphism
for every `E ∈ D_qc(h_S)`.  It satisfies the hypotheses of
`isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect`. -/
theorem exists_isPullback_isPerfect_baseSpace (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) [IsAffine S] [IsLocallyNoetherian S] :
    ∃ (sq : IsPullback (𝟙 (AlgebraicSpace.baseSpace B S hS)) (𝟙 (AlgebraicSpace.baseSpace B S hS))
        (𝟙 (AlgebraicSpace.baseSpace B S hS)) (representedSpaceMap B S hS (𝟙 (baseObj B S hS))))
      (hg : IsQcqsHom (𝟙 (AlgebraicSpace.baseSpace B S hS)))
      (hN : IsNoetherian B S hS (AlgebraicSpace.baseSpace B S hS).1)
      (hv : IsFlat B S hS (representedSpaceMap B S hS (𝟙 (baseObj B S hS))).hom),
      IsProperHom (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
        Space.IsPerfect B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S
          hS ⟶ _).hom ∧
        ∀ E : (AlgebraicSpace.Dqc (AlgebraicSpace.baseSpace B S hS)).FullSubcategory,
          IsIso ((upperTimesBaseChange sq hg hN.1 hN.2.1 hv).app E) := by
  obtain ⟨sq, hg, hN, hv, hp, hperf, -, -, -⟩ :=
    upperTimesBaseChange_etale_perfect_nonVacuity B S hS
  exact ⟨sq, hg, hN, hv, hp, hperf, fun E ↦
    isIso_upperTimesBaseChange_app_of_isFlat_of_isPerfect sq hg hp hN hN hN hv hperf E⟩

end DCAG.Examples
