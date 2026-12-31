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
public import Preliminaries.MoreOnAlgebra.ExtensionModelIsoComponent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.NonVacuity
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.Support
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NonVacuity
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.BaseChange.BoundedCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.RelativelyPerfect

/-!
# Non-vacuity of the statements of
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Locus/` (GL26 Proposition
12.8)

Every hypothesis-carrying notion of
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Locus/` is satisfiable.

* **Proposition 12.8** (`isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd`,
  `prop:relatively_perfect_locus`): its hypotheses are
  proper flat morphisms `f₁`, `f₂` to a Noetherian space (for one locus alone the flatness of the
  other morphism is enough), satisfiable by
  `setup_hypotheses_satisfiable` (the base space of
  an affine locally Noetherian scheme, identity morphisms), with the zero kernel
  `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`; for it both loci are all of `|S'|`
  (`isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd_nonVacuity`), so the loci are not empty for
  trivial reasons.
* **Lemma 6.7** (`Perfectness.isOpen_setOf_exists_represents_perf_pull`): its hypotheses hold for
  `E = 0` on every
  Noetherian algebraic space, and then the set in its conclusion is all of `|X|`
  (`perfectFibreLocus_of_isZero`).
* `openPointsSubspace`: every algebraic space has the open subset `W = |X|`
  (`nonVacuity_openPointsSubspace`).
* `isCompactGeneratorQc_pull`: an identity is quasi-affine
  (`AlgebraicSpace.isQuasiAffineHom_of_isIso`), and `D_qc` of a quasi-compact quasi-separated space
  has a compact generator (`RelativelyQuasiPerfect.exists_isCompactGeneratorQc`).
* `RelativelyQuasiPerfect.isQuasiPerfect_of_compactGenerator`: `E = 0` satisfies its hypothesis for
  every compact generator, `Rf_*(0 ⊗^L G) ≅ 0` being perfect.

## Main results

* `DCAG.Examples.isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd_nonVacuity`:
  non-vacuity of Proposition 12.8: a zero kernel lies in `D^b_coh(Y₁ ×_{S'} Y₂)` and both of its
  relatively perfect loci are all of `|S'|`.
* `DCAG.Examples.perfectFibreLocus_of_isZero`: non-vacuity of Lemma 6.7: for `M ≅ 0`
  (which lies in `D^b_coh`) the derived fibre is perfect at every point.
* `DCAG.Examples.nonVacuity_openPointsSubspace`: non-vacuity of `openPointsSubspace`: the
  whole space is the open subspace with point set `|X|`.

## References

* [GL26] Proposition 12.8.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Examples

open DCAG.Openness

open DCAG.AlgebraicSpace

open DCAG.BaseChange

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Non-vacuity of Proposition 12.8**: a zero kernel lies in `D^b_coh(Y₁ ×_{S'} Y₂)` and both
of its relatively perfect loci are all of `|S'|`. -/
theorem isOpen_relPerfLocusFst_and_isOpen_relPerfLocusSnd_nonVacuity {S' Y₁ Y₂ : AlgebraicSpaces B S
    hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') {K : D B S hS (pullback f₁ f₂)} (hK : IsZero K) :
    DbCoh _ K ∧ relPerfLocusFst f₁ f₂ K = Set.univ ∧ relPerfLocusSnd f₁ f₂ K = Set.univ := by
  refine ⟨dbCoh_of_isZero hK, Set.eq_univ_of_forall fun p ↦ ?_, Set.eq_univ_of_forall fun p ↦ ?_⟩
  · obtain ⟨x, hx⟩ := Representative.exists_represents p
    exact ⟨x, hx, (nonVacuity_isRelPerfOver_of_baseChangeKernel f₁ f₂ x.hom hK).2.1⟩
  · obtain ⟨x, hx⟩ := Representative.exists_represents p
    exact ⟨x, hx, (nonVacuity_isRelPerfOver_of_baseChangeKernel f₁ f₂ x.hom hK).2.2⟩

/-- **Non-vacuity of Lemma 6.7**: for `M ≅ 0` (which lies in `D^b_coh`) the derived fibre is
perfect at every point. -/
theorem perfectFibreLocus_of_isZero {Y : AlgebraicSpaces B S hS} {M : D B S hS Y}
    (hM : IsZero M) : DbCoh Y M ∧ perfectFibreLocus M = Set.univ := by
  refine ⟨dbCoh_of_isZero hM, Set.eq_univ_of_forall fun q ↦ ?_⟩
  obtain ⟨s, hs⟩ := Representative.exists_represents q
  exact ⟨s, hs, perf_of_isZero (isZero_pull_obj _ hM)⟩

/-- **Non-vacuity of `openPointsSubspace`**: the whole space is the open subspace with point set
`|X|`. -/
theorem nonVacuity_openPointsSubspace (X : AlgebraicSpaces B S hS) :
    Set.range (ptsMap (openPointsSubspaceHom B S hS _ (Set.univ : Set (Pts X)) isOpen_univ)) =
      Set.univ :=
  range_ptsMap_openPointsSubspaceHom _ _

end DCAG.Examples
