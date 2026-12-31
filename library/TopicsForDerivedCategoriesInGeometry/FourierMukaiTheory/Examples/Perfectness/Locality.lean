/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import Preliminaries.Topology.Specialization.Lifting
public import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
public import Preliminaries.MoreOnAlgebra.FiniteTorDimension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateDerived
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.AlgebraicSpace.Conservative
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.NotionsNonVacuity
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Descent
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Etale
public import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.Representatives

/-!
# Non-vacuity of the hypotheses of
`library/TopicsForDerivedCategoriesInGeometry/Perfectness/Locality/`

The hypothesis-carrying notions of GL26 Lemmas 3.5 (`lem:perf_pullback_characterize`), 3.7
(`lem:pseudocoherence_affine_faithfully_flat_cover`) and 3.8
(`lem:pullback_is_perfect_iff_for_some_or_all_in_equivalence_class`) are satisfiable.

* **Lemma 3.5**: over an affine, locally Noetherian base scheme `S` (e.g. `Spec k`), the base space
  is quasi-compact and quasi-separated (it is Noetherian,
  `AlgebraicSpace.isNoetherianSpace_baseSpace`), so it has an étale presentation
  (`exists_isEtalePresentation`), and `0` is perfect
  (`nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull`).
* **Lemma 3.7**: the base space is Noetherian, `𝟙` is faithfully flat
  (`nonVacuity_faithfullyFlat`), and `0 ∈ D_qc` is pseudo-coherent and perfect
  (`nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull`).
* **Lemma 3.8**: every point has a representative
  (`AlgebraicSpace.Representative.exists_represents`) and `0` is pseudo-coherent
  (`nonVacuity_exists_dbCoh_pull_iff_forall_dbCoh_pull`).

## Main results

* `DCAG.Examples.nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull`: non-vacuity of
  Lemma 3.5.
* `DCAG.Examples.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull`: a faithfully flat
  morphism of Noetherian spaces and a pseudo-coherent and perfect object of `D_qc`, the hypotheses
  under which these properties are tested on a cover (Lemma 3.7).
* `DCAG.Examples.nonVacuity_exists_dbCoh_pull_iff_forall_dbCoh_pull`: non-vacuity of Lemma
  3.8: every point `p ∈ |X|` has a representative, and `0 ∈ D(X)` is pseudo-coherent.

## References

* [GL26] Lemmas 3.5, 3.7 and 3.8.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open ZeroObject

namespace DCAG.Examples

open DCAG.Perfectness

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.5**: over an affine, locally Noetherian base scheme, the base space
is quasi-compact and quasi-separated, it has an étale presentation (from an affine scheme), and
`0 ∈ D(X)` is perfect. -/
theorem nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull
    [IsAffine S] [IsLocallyNoetherian S] :
    IsQuasiCompactSpace B S hS (AlgebraicSpace.baseSpace B S hS).1 ∧
      IsQuasiSeparatedSpace (AlgebraicSpace.baseSpace B S hS) ∧
      (∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ AlgebraicSpace.baseSpace B S hS),
        IsEtalePresentation s) ∧
      Perf (AlgebraicSpace.baseSpace B S hS) (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) := by
  have hN := isNoetherianSpace_baseSpace B S hS
  obtain ⟨T, s, -, hs⟩ := exists_isEtalePresentation _ hN.1 hN.2.1
  exact ⟨hN.1, hN.2.1, ⟨_, s, hs⟩, perf_of_isZero (isZero_zero _)⟩

variable (B S hS) in
/-- **Non-vacuity of Lemma 3.7**: over an affine, locally Noetherian base scheme, the base space
`X` is Noetherian, `𝟙 X` is faithfully flat, and `0 ∈ D_qc(X)` is pseudo-coherent and
perfect. -/
theorem nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull
    [IsAffine S] [IsLocallyNoetherian S] :
    IsNoetherianSpace (AlgebraicSpace.baseSpace B S hS) ∧ IsFlatHom
      (𝟙 (AlgebraicSpace.baseSpace B S hS)) ∧
      IsSurjective B S hS (𝟙 (AlgebraicSpace.baseSpace B S hS) : AlgebraicSpace.baseSpace B S hS ⟶
        _).hom ∧
      Dqc (AlgebraicSpace.baseSpace B S hS) (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) ∧
      AlgebraicSpace.IsPseudoCoherent (AlgebraicSpace.baseSpace B S hS)
        (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) ∧
      Perf (AlgebraicSpace.baseSpace B S hS) (0 : D B S hS (AlgebraicSpace.baseSpace B S hS)) :=
  ⟨isNoetherianSpace_baseSpace B S hS,
    (nonVacuity_faithfullyFlat _).1,
    (nonVacuity_faithfullyFlat _).2.1,
    dqc_of_isZero (isZero_zero _), isPseudoCoherent_of_isZero (isZero_zero _),
    perf_of_isZero (isZero_zero _)⟩

/-- **Non-vacuity of Lemma 3.8**: every point `p ∈ |X|` has a representative, and `0 ∈ D(X)` is
pseudo-coherent. -/
theorem nonVacuity_exists_dbCoh_pull_iff_forall_dbCoh_pull {X : AlgebraicSpaces B S hS}
    (p : Pts X) :
    (∃ x : Representative X, x.Represents p) ∧ AlgebraicSpace.IsPseudoCoherent X (0 : D B S hS X) :=
  ⟨Representative.exists_represents p, isPseudoCoherent_of_isZero (isZero_zero _)⟩

/-- Example: over `Spec k`, `k` a field, the base space is Noetherian and has an étale presentation,
as the tests of perfectness and pseudo-coherence on covers ask ([GL26, Lemmas 3.5 and 3.7]). -/
example (k : Type u) [Field k] (B : BigFppfSite.{u}) (hk : B.Contains (Spec (.of k)))
    :
    (∃ (U : AlgebraicSpaces B _ hk) (s : U ⟶ AlgebraicSpace.baseSpace B _ hk),
      IsEtalePresentation s) ∧
      IsNoetherianSpace (AlgebraicSpace.baseSpace B _ hk) :=
  ⟨(nonVacuity_perf_iff_exists_isEtalePresentation_perf_pull B _ hk).2.2.1,
    (nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull B _ hk).1⟩

end DCAG.Examples
