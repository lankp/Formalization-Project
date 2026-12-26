/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.Polynomial.Laurent
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The coordinate rings of a parabola and of a hyperbola

## Main definitions

* `MvPolynomial.quotientParabolaEquiv`: `R[X₀, X₁]/(X₁ - aX₀²)` is the polynomial ring `R[X₀]`.
* `MvPolynomial.quotientHyperbolaEquiv`: for a unit `a`, `R[X₀, X₁]/(X₀X₁ - a)` is the ring of
  Laurent polynomials `R[X₀, X₀⁻¹]`.
-/

namespace MvPolynomial

variable {R : Type*} [CommRing R]

/-- The ring of the parabola: `R[X₀, X₁]/(X₁ - aX₀²)` is the polynomial ring `R[X₀]`. -/
noncomputable def quotientParabolaEquiv (a : R) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {(X 1 - C a * X 0 ^ 2 : MvPolynomial (Fin 2) R)}) ≃+*
      Polynomial R := by
  let I := Ideal.span {(X 1 - C a * X 0 ^ 2 : MvPolynomial (Fin 2) R)}
  have h : Ideal.Quotient.mk I (X 1) =
      Ideal.Quotient.mk I (C a) * Ideal.Quotient.mk I (X 0) ^ 2 := by
    rw [← map_pow, ← map_mul]; exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
  refine RingEquiv.ofRingHom
    (Ideal.Quotient.lift I (eval₂Hom Polynomial.C
      ![Polynomial.X, Polynomial.C a * Polynomial.X ^ 2]) ?_)
    (Polynomial.eval₂RingHom ((Ideal.Quotient.mk I).comp C) (Ideal.Quotient.mk I (X 0))) ?_ ?_
  · refine fun r hr ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 ?_ hr
    simp [RingHom.mem_ker]
  · refine Polynomial.ringHom_ext (fun r ↦ ?_) ?_
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C]
      exact eval₂_C _ _ r
    · rw [RingHom.comp_apply, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_X]
      exact eval₂_X _ _ 0
  · refine Ideal.Quotient.ringHom_ext (ringHom_ext (fun r ↦ ?_) fun i ↦ ?_)
    · change Polynomial.eval₂RingHom _ _ (eval₂Hom _ _ (C r)) = Ideal.Quotient.mk I (C r)
      simp
    · change Polynomial.eval₂RingHom _ _ (eval₂Hom _ _ (X i)) = Ideal.Quotient.mk I (X i)
      fin_cases i
      · simp
      · simpa using h.symm

/-- The ring of the hyperbola: for a unit `a` of `R`, `R[X₀, X₁]/(X₀X₁ - a)` is the ring of Laurent
polynomials `R[X₀, X₀⁻¹]`. -/
noncomputable def quotientHyperbolaEquiv (a : Rˣ) :
    (MvPolynomial (Fin 2) R ⧸
        Ideal.span {(X 0 * X 1 - C (a : R) : MvPolynomial (Fin 2) R)}) ≃+* LaurentPolynomial R := by
  let I := Ideal.span {(X 0 * X 1 - C (a : R) : MvPolynomial (Fin 2) R)}
  have h : Ideal.Quotient.mk I (X 0) * Ideal.Quotient.mk I (X 1) = Ideal.Quotient.mk I (C a) := by
    rw [← map_mul]; exact Ideal.Quotient.eq.2 (Ideal.mem_span_singleton_self _)
  have hC : Ideal.Quotient.mk I (C (a : R)) * Ideal.Quotient.mk I (C ((a⁻¹ : Rˣ) : R)) = 1 := by
    rw [← map_mul, ← C_mul, a.mul_inv, C_1, map_one]
  let x : (MvPolynomial (Fin 2) R ⧸ I)ˣ :=
    ⟨Ideal.Quotient.mk I (X 0),
      Ideal.Quotient.mk I (X 1) * Ideal.Quotient.mk I (C ((a⁻¹ : Rˣ) : R)),
      by rw [← mul_assoc, h, hC], by rw [mul_comm, ← mul_assoc, h, hC]⟩
  refine RingEquiv.ofRingHom
    (Ideal.Quotient.lift I (eval₂Hom LaurentPolynomial.C
      ![LaurentPolynomial.T 1, LaurentPolynomial.C (a : R) * LaurentPolynomial.T (-1)]) ?_)
    (LaurentPolynomial.eval₂ ((Ideal.Quotient.mk I).comp C) x) ?_ ?_
  · refine fun r hr ↦ (Ideal.span_singleton_le_iff_mem (RingHom.ker _)).2 ?_ hr
    rw [RingHom.mem_ker]
    simp only [map_sub, map_mul, coe_eval₂Hom, eval₂_X, eval₂_C, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    rw [mul_left_comm, ← LaurentPolynomial.T_add]
    simp
  · refine IsLocalization.ringHom_ext (Submonoid.powers (Polynomial.X : Polynomial R))
      (Polynomial.ringHom_ext (fun r ↦ ?_) ?_)
    · rw [RingHom.comp_apply, RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        LaurentPolynomial.eval₂_toLaurent,
        Polynomial.eval₂_C]
      exact (eval₂_C _ _ r).trans (by simp)
    · rw [RingHom.comp_apply, RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        LaurentPolynomial.eval₂_toLaurent,
        Polynomial.eval₂_X]
      exact (eval₂_X _ _ 0).trans (by simp)
  · refine Ideal.Quotient.ringHom_ext (ringHom_ext (fun r ↦ ?_) fun i ↦ ?_)
    · change LaurentPolynomial.eval₂ _ _ (eval₂Hom _ _ (C r)) = Ideal.Quotient.mk I (C r)
      simp
    · change LaurentPolynomial.eval₂ _ _ (eval₂Hom _ _ (X i)) = Ideal.Quotient.mk I (X i)
      fin_cases i
      · simp [x]
      · have : Ideal.Quotient.mk I (C (a : R)) * (Ideal.Quotient.mk I (X 1) *
            Ideal.Quotient.mk I (C ((a⁻¹ : Rˣ) : R))) = Ideal.Quotient.mk I (X 1) := by
          rw [mul_left_comm, hC, mul_one]
        simpa [x, zpow_neg_one] using this

end MvPolynomial
