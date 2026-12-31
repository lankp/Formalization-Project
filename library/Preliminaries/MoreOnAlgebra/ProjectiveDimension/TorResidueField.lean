/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import Preliminaries.CommutativeAlgebra.Catenary.Basic
public import Mathlib
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.ReductionModNonzerodivisor
public import Preliminaries.CommutativeAlgebra.Homology.FiniteFreeComplex.TrivialIsoOfExact
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.GlobalDimension
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.LiftAcyclicComplex
public import Preliminaries.MoreOnAlgebra.Perfect.BaseChange
public import Preliminaries.MoreOnAlgebra.Perfect.Local
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative
public import Preliminaries.MoreOnAlgebra.Projective.Nakayama
public import Preliminaries.MoreOnAlgebra.Projective.StablyFreeLift
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Local
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.Defs
public import Preliminaries.MoreOnAlgebra.TorAmplitude.FaithfullyFlat
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.MoreOnAlgebra.Dualizing.LocalizationCriterion
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent

/-!
# Finite projective dimension from the vanishing of Tor against the residue field

A finite module `M` over a Noetherian local ring `R` with residue field `k` has finite projective
dimension if $\operatorname{Tor}^R_p(M,k)=0$ for all large `p`.

## Main results

* `Module.projectiveDimension_ne_top_of_isZero_tor_residueField`: the statement above.
* `Module.projectiveDimension_ne_top_of_isPerfectModule`: a finite perfect module over a
  Noetherian ring has finite projective dimension.

## References

* [Stacks] Tags 09PC and 09PX.

## Tags

projective dimension, Tor, residue field, perfect complex
-/

public section

universe u

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

namespace Module

/-- A finite perfect module over a Noetherian ring has finite projective dimension
(AxiomMath's file `RingTheory/DividedPowers/CompleteIntersection/RegularSequenceTFAE.lean`, in the
proof of Stacks, Tag 09PX). -/
theorem projectiveDimension_ne_top_of_isPerfectModule {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : DCAG.Perfect.IsPerfectModule (R := R) M) : projectiveDimension R M ≠ ⊤ := by
  obtain ⟨e, F, hFP, hzero⟩ :=
    (DCAG.Perfect.isPerfectModule_iff_exists_finite_projective_resolution M).1 hM
  have : QuasiIso F.π := F.quasiIso
  let Fleft : ObjectProperty.LeftResolution
      (fun X : ModuleCat.{u} R ↦ CategoryTheory.Projective X ∧ Module.Finite R X)
      (ModuleCat.of R M) :=
    { complex := F.complex
      property := fun i ↦
        have : Module.Projective R (F.complex.X i) := (hFP i).2
        ⟨ModuleCat.projective_of_categoryTheory_projective (F.complex.X i), (hFP i).1⟩
      hasHomology := F.hasHomology
      π := F.π }
  exact (projectiveDimension_ne_top_iff _).2 ⟨e,
    (ModuleCat.hasProjectiveDimensionLE_iff_exists_leftResolution_projective_finite _ e).2
      ⟨Fleft, hzero⟩⟩

/-- Let `R` be a Noetherian local ring with residue field `k` and let `M` be a finite `R`-module
with $\operatorname{Tor}^R_p(M,k)=0$ for all `p > n`. Then `M` has finite projective dimension. This
rests on AxiomMath's `isPerfect_and_torAmplitude_of_flat_local_of_regular_closedFibre` (Stacks, Tag
09PC), for the identity of `R`, and `isZero_tensorComplex_of_eventualTor`. -/
theorem projectiveDimension_ne_top_of_isZero_tor_residueField {R : Type u} [CommRing R]
    [IsNoetherianRing R] [IsLocalRing R] (M : Type u) [AddCommGroup M] [Module R M]
    [Module.Finite R M] (n : ℕ)
    (h : ∀ p : ℕ, n < p → IsZero (((Tor (ModuleCat.{u} R) p).obj (ModuleCat.of R M)).obj
      (ModuleCat.of R (IsLocalRing.ResidueField R)))) :
    projectiveDimension R M ≠ ⊤ := by
  have hm : Ideal.map (algebraMap R R) (IsLocalRing.maximalIdeal R) =
      IsLocalRing.maximalIdeal R := Ideal.map_id _
  have hreg : IsRegularLocalRing (R ⧸ Ideal.map (algebraMap R R) (IsLocalRing.maximalIdeal R)) := by
    rw [hm]
    let _ := Ideal.Quotient.field (IsLocalRing.maximalIdeal R)
    infer_instance
  obtain ⟨d, hdim⟩ := DCAG.RegularLocalRing.KernelRegularity.exists_natCast_eq_ringKrullDim
    (R ⧸ Ideal.map (algebraMap R R) (IsLocalRing.maximalIdeal R))
  let e : ModuleCat.of R (IsLocalRing.ResidueField R) ≅
      ModuleCat.of R (IsLocalRing.maximalIdeal R).ResidueField :=
    (LinearEquiv.ofBijective
      ((Algebra.linearMap (R ⧸ IsLocalRing.maximalIdeal R) _).restrictScalars R)
      (IsLocalRing.maximalIdeal R).bijective_algebraMap_quotient_residueField).toModuleIso
  have hM := Dualizing.isPseudoCoherent_singleFunctor_obj (ModuleCat.of R M)
  refine projectiveDimension_ne_top_of_isPerfectModule M
    (DCAG.Perfect.isPerfect_and_torAmplitude_of_flat_local_of_regular_closedFibre
      (A := R) (B := R) (-(n : ℤ)) 0 d hdim _ hM fun F hFbd hFflat hF i hi ↦ ?_).1
  obtain ⟨eF⟩ := hF
  refine DCAG.CompleteIntersection.isZero_tensorComplex_of_eventualTor (ModuleCat.of R M) _ n
    (fun p hp ↦ (h p hp).of_iso (((Tor (ModuleCat.{u} R) p).obj _).mapIso e.symm)) F hFbd hFflat
    ?_ i hi
  let Φ := ModuleCat.restrictScalars (algebraMap R R)
  exact eF.symm ≪≫ Φ.mapDerivedCategoryFactors.app
      ((CochainComplex.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)) ≪≫
    DerivedCategory.Q.mapIso ((HomologicalComplex.singleMapHomologicalComplex Φ
      (ComplexShape.up ℤ) 0).app (ModuleCat.of R M)) ≪≫
    (DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).mapIso
      ((ModuleCat.restrictScalarsId' (algebraMap R R) rfl).app (ModuleCat.of R M))

end Module
