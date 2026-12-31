/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.IsIntegral

/-!
# Integrally closed domains

## Main results

* `IsIntegrallyClosed.of_retraction`: a direct summand of an integrally closed domain is integrally
  closed.
* `MvPolynomial.isIntegrallyClosed`: a polynomial ring in finitely many variables over an integrally
  closed domain is integrally closed.

## Tags

integrally closed, direct summand, polynomial ring
-/

public section

/-- A ring `A` which is a direct summand, as an `A`-module, of an integrally closed domain `B` is
integrally closed. -/
theorem IsIntegrallyClosed.of_retraction {A B : Type*} [CommRing A] [CommRing B]
    [IsDomain B] [IsIntegrallyClosed B] [Algebra A B] (ρ : B →ₗ[A] A) (hρ : ρ 1 = 1) :
    IsIntegrallyClosed A := by
  have hinj : Function.Injective (algebraMap A B) := fun x y h ↦ by
    simpa [Algebra.algebraMap_eq_smul_one, hρ] using congr(ρ $h)
  have : IsDomain A := hinj.isDomain (algebraMap A B)
  have : FaithfulSMul A B := (faithfulSMul_iff_algebraMap_injective A B).2 hinj
  rw [isIntegrallyClosed_iff (FractionRing A)]
  intro x hx
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := A) x
  let g : FractionRing A →ₐ[A] FractionRing B := IsFractionRing.liftAlgHom (K := FractionRing A)
    (g := Algebra.ofId A (FractionRing B)) (FaithfulSMul.algebraMap_injective A (FractionRing B))
  obtain ⟨c, hc⟩ := (isIntegrallyClosed_iff (FractionRing B)).1 ‹_›
    ((hx.map g).tower_top (A := B))
  have hb' : algebraMap A B b ≠ 0 := by simpa using nonZeroDivisors.ne_zero hb
  have h : algebraMap A B b * c = algebraMap A B a := by
    apply FaithfulSMul.algebraMap_injective B (FractionRing B)
    rw [map_mul, hc, map_div₀, AlgHom.commutes, AlgHom.commutes, ← IsScalarTower.algebraMap_apply,
      ← IsScalarTower.algebraMap_apply]
    refine mul_div_cancel₀ _ ?_
    simpa using nonZeroDivisors.ne_zero hb
  refine ⟨ρ c, ?_⟩
  have h2 : b * ρ c = a := by
    have := congr(ρ $h)
    rwa [← Algebra.smul_def, map_smul, Algebra.algebraMap_eq_smul_one, map_smul, hρ, smul_eq_mul,
      smul_eq_mul, mul_one] at this
  rw [eq_div_iff (by simpa using nonZeroDivisors.ne_zero hb), ← map_mul, mul_comm, h2]

/-- A polynomial ring in finitely many variables over an integrally closed domain is integrally
closed. -/
theorem MvPolynomial.isIntegrallyClosed (R : Type*) [CommRing R] (σ : Type*) [Finite σ]
    [IsDomain R] [IsIntegrallyClosed R] : IsIntegrallyClosed (MvPolynomial σ R) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e h => exact .of_equiv (MvPolynomial.renameEquiv R e).toRingEquiv
  | h_empty => exact .of_equiv (MvPolynomial.isEmptyRingEquiv R PEmpty).symm
  | h_option h => exact .of_equiv (MvPolynomial.optionEquivLeft R _).symm.toRingEquiv
