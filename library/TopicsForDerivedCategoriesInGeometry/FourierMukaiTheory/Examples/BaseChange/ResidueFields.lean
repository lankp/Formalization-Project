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
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectViaCoherent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Perfectness.Locus

/-!
# Perfect complexes tested on residue fields: a Noetherian base

The hypotheses of [GL26, Lemma 6.5] hold for a Noetherian base scheme and the zero object.

## Main results

* `DCAG.Examples.perf_iff_forall_dbCoh_tensorObj_push_residueRep_nonVacuity`: non-vacuity
  of Lemma 6.5.

## References

* [GL26] Lemma 6.5.
-/

universe u

namespace DCAG.Examples

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.BaseChange
open DCAG.Perfectness
open ZeroObject DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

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
