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
public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectViaCoherent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Perfectness.Locus

/-!
# Perfect complexes tested on residue fields: a Noetherian base

On a Noetherian scheme `X`, an object of `D^b_coh(X)` is perfect if and only if its tensor products
with the residue fields at the closed points are in `D^b_coh(X)` ([GL26, Lemma 6.5]).  The
hypotheses hold for a Noetherian base scheme and the zero object.

## Main results

* `DCAG.Examples.perf_iff_forall_dbCoh_tensorObj_push_residueRep_nonVacuity`: non-vacuity of
  `perf_iff_forall_dbCoh_tensorObj_push_residueRep`.

## References

* [GL26] Lemma 6.5.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.BaseChange
open DCAG.Perfectness
open ZeroObject DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance] pointTopology

/-- **Non-vacuity of Lemma 6.5**: for a Noetherian base scheme `S`, the object `S` of the site
(`Over.mk (𝟙 S)`, the base space) is a Noetherian scheme and `E = 0` lies in `D^b_coh` there, so
the hypotheses of `perf_iff_forall_dbCoh_tensorObj_push_residueRep` are satisfiable. -/
theorem perf_iff_forall_dbCoh_tensorObj_push_residueRep_nonVacuity [IsNoetherian S] :
    ∃ T₀ : BigFppfOver B S hS, IsNoetherian ((BigFppfOver.toScheme B S hS).obj T₀) ∧
      DbCoh (Space.representedSpace T₀) (0 : D B S hS (Space.representedSpace T₀)) :=
  ⟨Over.mk (𝟙 (B.obj hS)), inferInstanceAs (IsNoetherian S),
      isOpen_setOf_exists_represents_perf_pull_nonVacuity _⟩

end DCAG.Examples
