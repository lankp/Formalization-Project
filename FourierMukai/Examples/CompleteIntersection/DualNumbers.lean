/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CompleteIntersection.ConormalConnectingHomNonzero
public import FourierMukai.CompleteIntersection.FiniteGeneration

/-!
# The example of the dual numbers

For a field `k`, the ring `R = k[t] / (t²)` is the quotient of the regular ring `k[t]` by the
regular sequence `(t²)`.  This file applies the hypersurface exact sequence
([Lan26l, Lemma 4.5]) and the finite generation of Ext over a complete intersection
([Lan26l, Theorem 4.7]) to `R`, which shows that their hypotheses are satisfied by a ring that is
not regular.

## Main results

* `FourierMukai.CompleteIntersection.exists_exact_diagonalExtSMul_quotientXSq`: the exact sequence
  for `k[t] → k[t] / (t²)`.
* `FourierMukai.CompleteIntersection.exists_finite_mvPolynomial_ext_quotientXSq`: for bounded
  complexes `M`, `N` with finite cohomology, $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ is finitely
  generated over a polynomial ring in one variable over `R`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 4.5 and
  Theorem 4.7.
-/

@[expose] public section

open CategoryTheory MvPolynomial Polynomial

open scoped nonZeroDivisors

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k : Type u) [Field k]

-- the ring `k[t] / (t²)`
set_option quotPrecheck false in
local notation "R₂" => k[X] ⧸ Ideal.span {(Polynomial.X : k[X]) ^ 2}

lemma X_sq_mem_nonZeroDivisors : (Polynomial.X : k[X]) ^ 2 ∈ k[X]⁰ :=
  mem_nonZeroDivisors_of_ne_zero (pow_ne_zero 2 Polynomial.X_ne_zero)

lemma ker_quotientXSqExtension :
    (quotientXSqExtension k).ker = Ideal.span {(Polynomial.X : k[X]) ^ 2} :=
  Ideal.mk_ker (I := Ideal.span {(Polynomial.X : k[X]) ^ 2})

lemma X_sq_mem_ker : (Polynomial.X : k[X]) ^ 2 ∈ (quotientXSqExtension k).ker :=
  (ker_quotientXSqExtension k).symm ▸ Ideal.mem_span_singleton_self _

/-- For `R = k[t] / (t²)`, there is a linear form on the conormal module of `k[t] → R` with value
`1` at the class of `t²`, and the sequence of [Lan26l, Lemma 4.5] is exact for all `M` and `N`. -/
theorem exists_exact_diagonalExtSMul_quotientXSq :
    ∃ ν : (quotientXSqExtension k).Cotangent →ₗ[R₂] R₂,
      ν (Algebra.Extension.Cotangent.mk ⟨_, X_sq_mem_ker k⟩) = 1 ∧
      ∀ (M N : DerivedCategory (ModuleCat.{u} R₂)) (n : ℤ),
        Function.Exact (diagonalExtSMul M N n (conormalExtClass (quotientXSqExtension k) ν))
          (fun u : ShiftedHom M N (n + 2) ↦ u.map (ModuleCat.restrictScalars.{u, u, u}
            (algebraMap (quotientXSqExtension k).Ring R₂)).mapDerivedCategory) := by
  obtain ⟨ν, hν⟩ := Algebra.Extension.Cotangent.exists_apply_mk_eq_one
    (P := quotientXSqExtension k) (X_sq_mem_nonZeroDivisors k) (ker_quotientXSqExtension k)
    (X_sq_mem_ker k)
  exact ⟨ν, hν, exact_diagonalExtSMul_shiftedHomMap (quotientXSqExtension k)
    (X_sq_mem_nonZeroDivisors k) (ker_quotientXSqExtension k) (X_sq_mem_ker k) ν hν⟩

/-- For `R = k[t] / (t²)`, there is a class in $\operatorname{Ext}^2_{R \otimes_k R}(R, R)$ through
which $\bigoplus_n \operatorname{Ext}^n_R(M, N)$ is a finitely generated module over a polynomial
ring in one variable over `R`, for all complexes `M` and `N` with bounded and finite cohomology. -/
theorem exists_finite_mvPolynomial_ext_quotientXSq :
    ∃ χ : Fin 1 → Abelian.Ext (diagonalModule k R₂) (diagonalModule k R₂) 2,
      ∀ M N : DerivedCategory (ModuleCat.{u} R₂),
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R₂ ↦ Module.Finite R₂ X) M →
        DerivedCategoryB.derivedCategoryBBounded
          (fun X : ModuleCat.{u} R₂ ↦ Module.Finite R₂ X) N →
        letI := extModuleOfClasses χ M N
        Module.Finite (MvPolynomial (Fin 1) R₂) (DirectSum ℤ fun n ↦ (M ⟶ N⟦n⟧)) := by
  have hreg : RingTheory.Sequence.IsWeaklyRegular k[X] [(Polynomial.X : k[X]) ^ 2] := by
    rw [RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    exact fun x y h ↦ (mul_cancel_left_mem_nonZeroDivisors (X_sq_mem_nonZeroDivisors k)).1 h
  exact exists_finite_mvPolynomial_ext hreg (Ideal.Quotient.mkₐ k _) Ideal.Quotient.mk_surjective
    ((ker_quotientXSqExtension k).trans (Ideal.ofList_singleton _).symm)

end FourierMukai.CompleteIntersection
