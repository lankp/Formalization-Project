/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Preliminaries.Topology.Specialization.Lifting
import Preliminaries.MoreOnAlgebra.TorAmplitude.NilpotentCertified
import Preliminaries.MoreOnAlgebra.FiniteTorDimension
import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
import Preliminaries.CohomologyOnSites.Slice.FlatLocality
import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentColimits
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.DerivedFibreSupport
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.DerivedNakayama
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded

/-!
# Derived fibres: the structure sheaf of a Noetherian algebraic space

The structure sheaf of a Noetherian algebraic space satisfies the hypotheses of [GL26, Lemma 2.9],
which computes the support by derived fibres; and the derived fibre of a Noetherian ring `R`, as a
complex in degree zero, is nonzero at every prime.

## Main results

* `DCAG.Examples.nonVacuity_supp_eq_derivedFibreSupport`: non-vacuity of Lemma 2.9
  (`lem:support_is_cohomological_for_finite_type_cohomology`): on every Noetherian algebraic space
  `X`, the structure sheaf `𝒪_X[0]` satisfies the hypotheses of `supp_eq_derivedFibreSupport`: it
  lies in `D_qc(X)`, and its cohomology sheaves (`𝒪_X` in degree `0`, `0` elsewhere) are coherent
  (Stacks 07UB, AxiomMath's `isCoherent_structureSheaf`).
* `DCAG.Examples.not_isZero_extendScalars_single_self`: non-vacuity: `FGHomology` holds
  for `R[0]` (`fgHomology_single_self`), and `isZero_extendScalars_residueField_iff` has content:
  over every Noetherian ring and at every prime the derived fibre of `R[0]` is nonzero, as it must
  be (`1` is not killed by an element outside `𝔭`).

## References

* [GL26] Lemma 2.9.
* [Stacks Project](https://stacks.math.columbia.edu), Tag 07UB.
-/

universe u

namespace DCAG.Examples

section DerivedFibreSupport

open _root_.CategoryTheory CategoryTheory.Limits _root_.AlgebraicGeometry AlgebraicGeometry.Space
  Opposite
open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open CochainComplex.DerivedExtensionScalars DCAG.AlgebraicSpace.DerivedNakayama

/-- **Non-vacuity of Lemma 2.9** (`lem:support_is_cohomological_for_finite_type_cohomology`): on
every Noetherian algebraic space `X`, the structure sheaf `𝒪_X[0]` satisfies the hypotheses of
`supp_eq_derivedFibreSupport`: it lies in `D_qc(X)`, and its cohomology sheaves (`𝒪_X`
in degree `0`,
`0` elsewhere) are coherent (Stacks 07UB, AxiomMath's `isCoherent_structureSheaf`).  A Noetherian
algebraic space exists: the base space of an affine Noetherian `S`
(`DCAG.Examples.nonVacuity_isPseudoCoherent_iff_isPseudoCoherent_pull`). -/
theorem nonVacuity_supp_eq_derivedFibreSupport (X :
    AlgebraicSpaces B S hS)
    (hN : DCAG.AlgebraicSpace.IsNoetherianSpace X) :
    Dqc X (DCAG.IntegralTransform.structureQcObj X).obj ∧
      ∀ j : ℤ, coh X ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS X.1 X.2) j).obj
          (DCAG.IntegralTransform.structureQcObj X).obj) := by
  have : Fact (HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :=
    ⟨hN.2.2⟩
  let O := DCAG.IntegralTransform.structureQcObj X
  refine ⟨O.property, fun n ↦ ⟨O.property n, ?_⟩⟩
  by_cases hn : n = 0
  · subst hn
    have hU := (isCoherent_structureSheaf B S hS X.1 X.2).toIsCoherentOnSite
    exact DCAG.SheafOfModules.isCoherentOnSite_of_iso
      ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm hU
  · rcases lt_or_gt_of_ne hn with h | h
    · exact DCAG.SheafOfModules.isCoherentOnSite_zero (DerivedCategory.isZero_of_isGE _ 0 n h
        (hX := DerivedCategory.instIsGEObjSingleFunctor _ _))
    · exact DCAG.SheafOfModules.isCoherentOnSite_zero (DerivedCategory.isZero_of_isLE _ 0 n h
        (hX := DerivedCategory.instIsLEObjSingleFunctor _ _))

end DerivedFibreSupport

section DerivedNakayama

open _root_.CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated ZeroObject

attribute [local instance] HasDerivedCategory.standard DerivedCategory.homologyFunctor_linear

open DCAG.AlgebraicSpace.DerivedNakayama

variable {R : Type u} [CommRing R]

open CochainComplex.DerivedExtensionScalars

/-- **Non-vacuity**: `FGHomology` holds for `R[0]` (`fgHomology_single_self`), and
`isZero_extendScalars_residueField_iff` has content: over every Noetherian ring and at every prime
the derived fibre of `R[0]` is nonzero, as it must be (`1` is not killed by an element outside `𝔭`).
-/
theorem not_isZero_extendScalars_single_self [IsNoetherianRing R] (p : Ideal R) [p.IsPrime] :
    ¬ IsZero ((totalDerivedExtensionScalars.{u, u, u} (algebraMap R p.ResidueField)).functor.obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) := by
  rw [isZero_extendScalars_residueField_iff p fgHomology_single_self]
  intro h
  let e : (DerivedCategory.homologyFunctor (ModuleCat.{u} R) 0).obj
    ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ≅
      ModuleCat.of R R :=
    (DerivedCategory.singleFunctorCompHomologyFunctorIso (ModuleCat.{u} R) 0).app
      (ModuleCat.of R R)
  obtain ⟨s, hs, hs0⟩ := h 0 (e.toLinearEquiv.symm (1 : R))
  apply hs
  have := congrArg e.toLinearEquiv hs0
  rw [map_smul, LinearEquiv.apply_symm_apply, map_zero, smul_eq_mul, mul_one] at this
  rw [this]
  exact p.zero_mem

end DerivedNakayama

end DCAG.Examples
