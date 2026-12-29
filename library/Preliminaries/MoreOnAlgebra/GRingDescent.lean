/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.RingHom.EssFiniteType
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Unramified
public import Mathlib.RingTheory.Unramified.LocalRing
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
public import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
public import Preliminaries.CommutativeAlgebra.GRing.FormallySmoothCompletion
public import Preliminaries.CommutativeAlgebra.Rig.AdicCompletionMap
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom

/-!
# Descent of G-rings along faithfully flat regular homomorphisms

If `A ⟶ B` is a faithfully flat regular homomorphism of rings and `B` is a G-ring, then so is `A`.
For a prime `p` of `A` and a prime `q` of `B` over `p`, the homomorphism `A_p ⟶ B_q ⟶ (B_q)^` is
regular and factors through the completion `A_p ⟶ (A_p)^`, and `(A_p)^ ⟶ (B_q)^` is faithfully flat;
so `A_p ⟶ (A_p)^` is regular.

## Main results

* `IsGRing.of_faithfullyFlat_of_isRegularRingHom`: the general statement.
* `IsGRing.of_faithfullyFlat_of_etale`: the case of an étale homomorphism.

## References

* [H. Matsumura, *Commutative ring theory*, Theorem 32.2]
* [Stacks Project, Tag 07NT](https://stacks.math.columbia.edu/tag/07NT)

## Tags

G-ring, regular homomorphism, faithfully flat descent, completion
-/

public section

universe u v

open IsLocalRing

/-- A ring with a faithfully flat Noetherian algebra is Noetherian. -/
private theorem isNoetherianRing_of_faithfullyFlat (A : Type u) (B : Type v) [CommRing A]
    [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B] [IsNoetherianRing B] :
    IsNoetherianRing A :=
  Submodule.IsNoetherian.of_isNoetherian_tensorProduct_of_faithfullyFlat (A := B)
    (isNoetherian_of_linearEquiv (Algebra.TensorProduct.rid A B B).symm.toLinearEquiv)

/-- **Descent of G-rings.**  If `A ⟶ B` is a faithfully flat regular homomorphism and `B` is a
G-ring, then `A` is a G-ring. -/
theorem IsGRing.of_faithfullyFlat_of_isRegularRingHom {A : Type u} {B : Type v} [CommRing A]
    [CommRing B] [Algebra A B] [Module.FaithfullyFlat A B]
    (hAB : IsRegularRingHom (algebraMap A B)) (hB : IsGRing B) : IsGRing A := by
  have := hB.1
  have := isNoetherianRing_of_faithfullyFlat A B
  refine ⟨inferInstance, fun p _ ↦ ?_⟩
  obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat (A := A) (B := B) ⟨p, ‹_›⟩
  have hpq : p = q.asIdeal.comap (algebraMap A B) := (congrArg PrimeSpectrum.asIdeal hq).symm
  let Ap := Localization.AtPrime p
  let Bq := Localization.AtPrime q.asIdeal
  let f : Ap →+* Bq := Localization.localRingHom p q.asIdeal (algebraMap A B) hpq
  let fc := adicCompletionMap f (maximalIdeal Ap) (maximalIdeal Bq) (map_maximalIdeal_le f)
  have hloc := (isRegularRingHom_tfae_localizations (algebraMap A B)).out 1 2
  have hf : IsRegularRingHom f := hloc.1 hAB p q.asIdeal hpq
  have hcomm : fc.comp (algebraMap Ap (AdicCompletion (maximalIdeal Ap) Ap)) =
      (algebraMap Bq (AdicCompletion (maximalIdeal Bq) Bq)).comp f :=
    adicCompletionMap_comp_algebraMap f _ _ _
  have : IsLocalHom fc := DCAG.FormalFibres.adicCompletionMap_isLocalHom f
  have hfc : fc.Flat := (adicCompletionMap_flat_iff f).2 hf.1
  refine isRegularRingHom_of_comp_of_flat_of_surjectiveOnSpec _ fc ?_ hfc ?_
  · rw [hcomm]
    let := ((algebraMap Bq (AdicCompletion (maximalIdeal Bq) Bq)).comp f).toAlgebra
    exact isRegularRingHom_comp f _ hf (hB.2 q.asIdeal) fun r _ ↦ r.isNoetherianRing_fiber _
  · let := fc.toAlgebra
    have : Module.Flat (AdicCompletion (maximalIdeal Ap) Ap)
      (AdicCompletion (maximalIdeal Bq) Bq) := hfc
    have := Module.FaithfullyFlat.of_flat_of_isLocalHom
      (A := AdicCompletion (maximalIdeal Ap) Ap) (B := AdicCompletion (maximalIdeal Bq) Bq)
    exact PrimeSpectrum.comap_surjective_of_faithfullyFlat

/-- **Descent of G-rings along faithfully flat étale homomorphisms.** -/
theorem IsGRing.of_faithfullyFlat_of_etale {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Module.FaithfullyFlat A B] [Algebra.Etale A B] (hB : IsGRing B) :
    IsGRing A :=
  have := hB.1
  have := isNoetherianRing_of_faithfullyFlat A B
  .of_faithfullyFlat_of_isRegularRingHom (isRegularRingHom_of_formallySmooth_of_flat A B) hB
