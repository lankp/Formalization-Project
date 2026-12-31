/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.LinearAlgebra.TensorProduct.Pi
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Defs
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.TensorProduct.Basic
import Mathlib.RingTheory.TensorProduct.Pi
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains

/-!
# Normal rings which are integral over a domain

Let `B` be a domain with fraction field `K`, and let `C` be a Noetherian normal ring which is
integral and torsion-free over `B`.  Then `C` is a finite product of normal domains $C_i$, each
$C_i \otimes_B K$ is the fraction field of $C_i$, and `C` is the integral closure of `B` in the ring
$C \otimes_B K$, which is the product of these fields.

## Main results

* `IsNormalRing.isReduced_tensorProduct`: the ring $K \otimes_B C$ is reduced.
* `IsNormalRing.isIntegralClosure_tensorProduct`: `C` is the integral closure of `B` in it.
-/

public section

open TensorProduct
open scoped nonZeroDivisors

universe u

variable {B : Type*} [CommRing B] [IsDomain B] (K : Type*) [Field K] [Algebra B K]
  [IsFractionRing B K]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- For a domain `A` which is integral and torsion-free over `B`, the ring $K \otimes_B A$ is a
field, and it is the fraction field of `A`. -/
theorem isField_and_isFractionRing_tensorProduct (A : Type*) [CommRing A] [IsDomain A]
    [Algebra B A] [Algebra.IsIntegral B A] [Module.IsTorsionFree B A] :
    IsField (K ⊗[B] A) ∧ IsFractionRing A (K ⊗[B] A) := by
  have : IsLocalization (Algebra.algebraMapSubmonoid A B⁰) (K ⊗[B] A) := inferInstance
  have hle : Algebra.algebraMapSubmonoid A B⁰ ≤ A⁰ := by
    rintro _ ⟨b, hb, rfl⟩
    exact mem_nonZeroDivisors_of_ne_zero ((map_ne_zero_iff _
      (FaithfulSMul.algebraMap_injective B A)).2 (nonZeroDivisors.ne_zero hb))
  have : IsDomain (K ⊗[B] A) := IsLocalization.isDomain_of_le_nonZeroDivisors (K ⊗[B] A) hle
  have hf : IsField (K ⊗[B] A) := isField_of_isIntegral_of_isField' (Field.toIsField K)
  refine ⟨hf, ?_⟩
  have := (faithfulSMul_iff_algebraMap_injective A (K ⊗[B] A)).2
    (IsLocalization.injective (K ⊗[B] A) hle)
  let := hf.toField
  refine .of_field A (K ⊗[B] A) fun z ↦ ?_
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq (Algebra.algebraMapSubmonoid A B⁰) z
  exact ⟨x, s, (eq_div_iff ((map_ne_zero_iff _ (IsLocalization.injective (K ⊗[B] A) hle)).2
    (nonZeroDivisors.ne_zero (hle s.2)))).2 (IsLocalization.mk'_spec _ x s)⟩

namespace IsNormalRing

variable {C : Type u} [CommRing C] [IsNoetherianRing C] [Algebra B C] [Algebra.IsIntegral B C]
  [Module.IsTorsionFree B C]

/-- A Noetherian normal ring which is integral and torsion-free over the domain `B` is a finite
product of normal domains with the same properties. -/
theorem exists_algEquiv_pi (hC : IsNormalRing C) :
    ∃ (n : ℕ) (A : Fin n → Type u) (_ : ∀ i, CommRing (A i)) (_ : ∀ i, Algebra B (A i)),
      (∀ i, IsDomain (A i) ∧ IsIntegrallyClosed (A i) ∧ Algebra.IsIntegral B (A i) ∧
        Module.IsTorsionFree B (A i)) ∧ Nonempty (C ≃ₐ[B] ∀ i, A i) := by
  have : IsReduced C := isReduced_ofLocalizationMaximal C fun p _ ↦
    have := (isNormalRing_iff.1 hC p).1
    inferInstance
  obtain ⟨n, A, _, hA, hA', ⟨e⟩⟩ := ((isIntegrallyClosed_tfae_of_finite_minimalPrimes
    (minimalPrimes.finite_of_isNoetherianRing C)).out 1 3 rfl rfl).1 hC
  let _ (i) : Algebra B (A i) := ((Pi.evalRingHom A i).comp
    (e.toRingHom.comp (algebraMap B C))).toAlgebra
  let e' : C ≃ₐ[B] ∀ i, A i := AlgEquiv.ofRingEquiv (f := e) fun b ↦ rfl
  refine ⟨n, A, _, _, fun i ↦ ⟨hA i, hA' i, ?_, ?_⟩, ⟨e'⟩⟩
  · exact .of_surjective ((Pi.evalAlgHom B A i).comp e'.toAlgHom)
      ((Function.surjective_eval i).comp e'.surjective)
  · refine .of_smul_eq_zero fun b x hx ↦ ?_
    have h : b • e'.symm (Pi.single i x) = 0 := by
      rw [← map_smul, ← Pi.single_smul, hx, Pi.single_zero, map_zero]
    exact (smul_eq_zero.1 h).imp_right fun h ↦ by simpa using h

variable (hC : IsNormalRing C)

include hC

/-- The ring $K \otimes_B C$ is reduced. -/
theorem isReduced_tensorProduct : IsReduced (K ⊗[B] C) := by
  obtain ⟨n, A, _, _, hA, ⟨e⟩⟩ := hC.exists_algEquiv_pi (B := B)
  have h (i) : IsReduced (K ⊗[B] A i) := by
    have := (hA i).1
    have := (hA i).2.2.1
    have := (hA i).2.2.2
    let := (isField_and_isFractionRing_tensorProduct (B := B) K (A i)).1.toField
    infer_instance
  let Φ := (Algebra.TensorProduct.congr (.refl (R := K) (A₁ := K)) e).trans
    (Algebra.TensorProduct.piRight B K K A)
  exact isReduced_of_injective Φ Φ.injective

/-- The ring `C` is the integral closure of `B` in $K \otimes_B C$. -/
theorem isIntegralClosure_tensorProduct : IsIntegralClosure C B (K ⊗[B] C) := by
  obtain ⟨n, A, _, _, hA, ⟨e⟩⟩ := hC.exists_algEquiv_pi (B := B)
  let Φ := (Algebra.TensorProduct.congr (.refl (R := K) (A₁ := K)) e).trans
    (Algebra.TensorProduct.piRight B K K A)
  have hΦ (c : C) (i) : Φ (algebraMap C _ c) i = algebraMap (A i) _ (e c i) := rfl
  have hinj (i) : Function.Injective (algebraMap (A i) (K ⊗[B] A i)) ∧
      ∀ x : K ⊗[B] A i, IsIntegral B x → ∃ y, algebraMap (A i) _ y = x := by
    have := (hA i).1
    have := (hA i).2.1
    have := (hA i).2.2.1
    have := (hA i).2.2.2
    have := (isField_and_isFractionRing_tensorProduct (B := B) K (A i)).2
    exact ⟨IsFractionRing.injective _ _, fun x hx ↦
      (IsIntegrallyClosed.isIntegral_iff (R := A i)).1 hx.tower_top⟩
  refine ⟨fun c c' h ↦ e.injective (funext fun i ↦ (hinj i).1 ?_), fun {x} ↦ ⟨fun hx ↦ ?_, ?_⟩⟩
  · rw [← hΦ, ← hΦ, h]
  · choose y hy using fun i ↦ (hinj i).2 (Φ x i)
      ((hx.map (Φ.restrictScalars B)).map (Pi.evalAlgHom B (fun i ↦ K ⊗[B] A i) i))
    exact ⟨e.symm y, Φ.injective (funext fun i ↦ by rw [hΦ, e.apply_symm_apply, hy])⟩
  · rintro ⟨c, rfl⟩
    exact (Algebra.IsIntegral.isIntegral (R := B) c).algebraMap

end IsNormalRing
