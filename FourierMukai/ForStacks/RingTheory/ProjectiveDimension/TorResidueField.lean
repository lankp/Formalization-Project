/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import StacksFrontier.Homology.Perfect.FibreDescent
import StacksFrontier.Homology.Perfect.Module
import StacksFrontier.Homology.PseudoCoherent.Coherent
import StacksFrontier.RingTheory.DividedPowers.CompleteIntersection.RegularSequenceQuotient

/-!
# Finite projective dimension from the vanishing of Tor against the residue field

A finite module `M` over a Noetherian local ring `R` with residue field `k` has finite projective
dimension if $\operatorname{Tor}^R_p(M,k)=0$ for all large `p`.

## Main results

* `Module.projectiveDimension_ne_top_of_isZero_tor_residueField`: the statement above.
* `DerivedCategory.isPseudoCoherent_singleFunctor_of_finite`: a finite module over a Noetherian
  ring is pseudo-coherent.
* `Module.projectiveDimension_ne_top_of_isPerfectModule`: a finite perfect module over a
  Noetherian ring has finite projective dimension.

## References

* [Stacks] Tags 09PC and 09PX.

## Tags

projective dimension, Tor, residue field, perfect complex
-/

universe u

open CategoryTheory CategoryTheory.Limits

attribute [local instance] HasDerivedCategory.standard

/-- A finite module over a Noetherian ring, placed in degree zero, is pseudo-coherent
(AxiomMath's file `RingTheory/DividedPowers/CompleteIntersection/RegularSequenceTFAE.lean`, in the
proof of Stacks, Tag 09PX). -/
theorem DerivedCategory.isPseudoCoherent_singleFunctor_of_finite {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M] :
    StacksDraft.PseudoCoherence.IsPseudoCoherent
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)) := by
  refine (StacksDraft.PseudoCoherence.pseudoCoherent_iff_boundedAbove_finite_homology
    _ 0 M).2.1.2 ⟨⟨0, fun i hi ↦ DerivedCategory.isZero_of_isLE _ 0 i hi⟩, fun i ↦ ?_⟩
  rcases lt_trichotomy i 0 with hi | rfl | hi
  · have := ModuleCat.isZero_iff_subsingleton.1 (DerivedCategory.isZero_of_isGE
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)) 0 i hi)
    exact Module.Finite.of_finite
  · exact (Module.Finite.equiv_iff ((DerivedCategory.singleFunctorCompHomologyFunctorIso
      (ModuleCat.{u} R) 0).app (ModuleCat.of R M)).toLinearEquiv).2 ‹Module.Finite R M›
  · have := ModuleCat.isZero_iff_subsingleton.1 (DerivedCategory.isZero_of_isLE
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R M)) 0 i hi)
    exact Module.Finite.of_finite

namespace Module

/-- A finite perfect module over a Noetherian ring has finite projective dimension
(AxiomMath's file `RingTheory/DividedPowers/CompleteIntersection/RegularSequenceTFAE.lean`, in the
proof of Stacks, Tag 09PX). -/
theorem projectiveDimension_ne_top_of_isPerfectModule {R : Type u} [CommRing R]
    [IsNoetherianRing R] (M : Type u) [AddCommGroup M] [Module R M] [Module.Finite R M]
    (hM : StacksDraft.Perfect.IsPerfectModule (R := R) M) : projectiveDimension R M ≠ ⊤ := by
  obtain ⟨e, F, hFP, hzero⟩ :=
    (StacksDraft.Perfect.isPerfectModule_iff_exists_finite_projective_resolution M).1 hM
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
  obtain ⟨d, hdim⟩ := Stacks.RegularLocalRing.KernelRegularity.exists_natCast_eq_ringKrullDim
    (R ⧸ Ideal.map (algebraMap R R) (IsLocalRing.maximalIdeal R))
  let e : ModuleCat.of R (IsLocalRing.ResidueField R) ≅
      ModuleCat.of R (IsLocalRing.maximalIdeal R).ResidueField :=
    (LinearEquiv.ofBijective
      ((Algebra.linearMap (R ⧸ IsLocalRing.maximalIdeal R) _).restrictScalars R)
      (IsLocalRing.maximalIdeal R).bijective_algebraMap_quotient_residueField).toModuleIso
  have hM := DerivedCategory.isPseudoCoherent_singleFunctor_of_finite (R := R) M
  refine projectiveDimension_ne_top_of_isPerfectModule M
    (StacksDraft.Perfect.isPerfect_and_torAmplitude_of_flat_local_of_regular_closedFibre
      (A := R) (B := R) (-(n : ℤ)) 0 d hdim _ hM fun F hFbd hFflat hF i hi ↦ ?_).1
  obtain ⟨eF⟩ := hF
  refine Stacks.CompleteIntersection.isZero_tensorComplex_of_eventualTor (ModuleCat.of R M) _ n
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
