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
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.IsOpen
import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.Ring
import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.Space

/-!
# The locus of perfectness: the zero object

The zero object satisfies the hypotheses of the statements on the locus where a complex is perfect:
over a ring, over an algebraic space, and for [GL26, Lemma 6.7].

## Main results

* `DCAG.Examples.exists_away_isPerfect_nonVacuity`: non-vacuity of
  `exists_away_isPerfect_of_isPerfect_baseChange`.
* `DCAG.Examples.range_pointsMap_subset_perfectLocus_nonVacuity`: non-vacuity of the
  hypotheses of `range_pointsMap_subset_perfectLocus` and `exists_lift_perfectLocusι`.
* `DCAG.Examples.isOpen_setOf_exists_represents_perf_pull_nonVacuity`: non-vacuity of
  Lemma 6.7.

## References

* [GL26] Lemma 6.7.
-/

universe u

namespace DCAG.Examples

section Ring

open _root_.CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

attribute [local instance] HasDerivedCategory.standard

open DCAG.Perfectness
open DCAG.Perfect

open ZeroObject in
/-- **Non-vacuity of `exists_away_isPerfect_of_isPerfect_baseChange`**: for every commutative ring
`R`, the zero object of `D(R)` is pseudo-coherent, bounded below, and has perfect
derived base change along `𝟙 R`. -/
theorem exists_away_isPerfect_nonVacuity {R : Type u} [CommRing R] :
    ∃ K : DerivedCategory (ModuleCat.{u} R),
      DCAG.PseudoCoherence.IsPseudoCoherent K ∧ (∃ c : ℤ, K.IsGE c) ∧
        IsPerfect ((totalDerivedExtensionScalars.{u, u, u} (RingHom.id R)).functor.obj K) := by
  have h0 : IsZero (0 : DerivedCategory (ModuleCat.{u} R)) := isZero_zero _
  exact ⟨0, isPseudoCoherent_of_isPerfect.{u, u} _ (isPerfect_of_isZero _ h0),
    ⟨0, DerivedCategory.TStructure.t.isGE_of_isZero h0 0⟩,
    isPerfect_of_isZero _ ((totalDerivedExtensionScalars.{u, u, u} (RingHom.id
        R)).functor.map_isZero
      h0)⟩

end Ring

section Space

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
  Opposite
open DCAG.Perfectness

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {Z : AlgebraicSpaces B S hS}

open ZeroObject in
/-- **Non-vacuity** of the hypotheses of `range_pointsMap_subset_perfectLocus` and
`exists_lift_perfectLocusι`: the zero object of `D(𝒪_Z)` is quasi-coherent, pseudo-coherent and
in `D^{≥ 0}`, and its pullback along every morphism `v : Y ⟶ Z` is perfect. -/
theorem range_pointsMap_subset_perfectLocus_nonVacuity {Y : AlgebraicSpaces B S hS}
    (v : Y ⟶ Z) :
    QcohDerived B S hS Z 0 ∧ (smallEtaleRingedSite B S hS Z.1 Z.2).IsPseudoCoherent 0 ∧
      (0 : DerivedCategory (AlgebraicGeometry.Space.Modules.{u, u} B S hS Z.1 Z.2)).IsGE 0 ∧
      (smallEtaleRingedSite B S hS Y.1 Y.2).IsPerfect
        ((smallEtaleDerivedModulePullback B S hS v).obj 0) :=
  ⟨fun n ↦ SheafOfModules.IsQuasicoherentOnSite.of_isZero
      ((DerivedCategory.homologyFunctor _ n).map_isZero (isZero_zero _)),
    RingedSite.isPseudoCoherent_of_isZero _ _ (isZero_zero _),
    (DerivedCategory.isGE_iff _ 0).2 fun i _ ↦
      (DerivedCategory.homologyFunctor _ i).map_isZero (isZero_zero _),
    isPerfect_of_isZero B S hS ((smallEtaleDerivedModulePullback B S hS v).map_isZero
      (isZero_zero _))⟩

end Space

section IsOpen

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
  Opposite
open DCAG.Perfectness
open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open ZeroObject

attribute [local instance] pointTopology

/-- **Non-vacuity of Lemma 6.7**: on every Noetherian algebraic space `X`, `E = 0` lies in
`D^b_coh(X)`; a Noetherian algebraic space exists (the base space of an affine Noetherian `S`,
`DCAG.Examples.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull`). -/
theorem isOpen_setOf_exists_represents_perf_pull_nonVacuity (X : AlgebraicSpaces B S hS) : DbCoh X
    (0 : D B S hS X) :=
  ⟨Dbqc_of_isZero (isZero_zero _), IsPseudoCoherent_of_isZero (isZero_zero _)⟩

end IsOpen

end DCAG.Examples
