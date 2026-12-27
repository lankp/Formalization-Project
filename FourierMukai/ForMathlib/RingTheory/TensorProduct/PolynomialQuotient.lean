/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.TensorProduct.Maps

/-!
# The tensor product of two quotients of a polynomial ring in one variable

For polynomials `p` and `q` over a commutative ring `k`, the tensor product
$k[t]/(p) \otimes_k k[t]/(q)$ is $k[x, y]/(p(x), q(y))$, where `x` is `t ⊗ 1` and `y` is `1 ⊗ t`.

## Main definitions

* `Polynomial.quotientTensorQuotientEquiv`: the isomorphism.
-/

@[expose] public section

open scoped TensorProduct

namespace Polynomial

variable {k : Type*} [CommRing k] (p q : k[X])

/-- The ideal $(p(x), q(y))$ of $k[x, y]$. -/
noncomputable def idealPair : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {aeval (MvPolynomial.X 0) p, aeval (MvPolynomial.X 1) q}

/-- The homomorphism $k[x, y]/(p(x), q(y)) \to k[t]/(p) \otimes_k k[t]/(q)$ with `x ↦ t ⊗ 1` and
`y ↦ 1 ⊗ t`. -/
noncomputable def quotientToTensorQuotient :
    (MvPolynomial (Fin 2) k ⧸ idealPair p q) →ₐ[k] (k[X] ⧸ Ideal.span {p}) ⊗[k]
      (k[X] ⧸ Ideal.span {q}) :=
  Ideal.Quotient.liftₐ _ (MvPolynomial.aeval ![Ideal.Quotient.mk _ X ⊗ₜ[k] 1,
    1 ⊗ₜ[k] Ideal.Quotient.mk _ X]) fun a ha ↦ by
      have h : idealPair p q ≤ RingHom.ker (MvPolynomial.aeval (R := k)
          ![(Ideal.Quotient.mk (Ideal.span {p}) X) ⊗ₜ[k] (1 : k[X] ⧸ Ideal.span {q}),
            (1 : k[X] ⧸ Ideal.span {p}) ⊗ₜ[k] (Ideal.Quotient.mk (Ideal.span {q}) X)]) := by
        refine Ideal.span_le.2 ?_
        rintro _ (rfl | rfl)
        · have e := aeval_algHom_apply (Algebra.TensorProduct.includeLeft.comp
            (Ideal.Quotient.mkₐ k (Ideal.span {p})) :
              k[X] →ₐ[k] (k[X] ⧸ Ideal.span {p}) ⊗[k] (k[X] ⧸ Ideal.span {q})) X p
          rw [aeval_X_left_apply] at e
          rw [SetLike.mem_coe, RingHom.mem_ker, ← aeval_algHom_apply, MvPolynomial.aeval_X]
          refine e.trans ?_
          have : Ideal.Quotient.mk (Ideal.span {p}) p = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self p)
          simp [this]
        · have e := aeval_algHom_apply (Algebra.TensorProduct.includeRight.comp
            (Ideal.Quotient.mkₐ k (Ideal.span {q})) :
              k[X] →ₐ[k] (k[X] ⧸ Ideal.span {p}) ⊗[k] (k[X] ⧸ Ideal.span {q})) X q
          rw [aeval_X_left_apply] at e
          rw [SetLike.mem_coe, RingHom.mem_ker, ← aeval_algHom_apply, MvPolynomial.aeval_X]
          refine e.trans ?_
          have : Ideal.Quotient.mk (Ideal.span {q}) q = 0 :=
            Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self q)
          simp [this]
      exact h ha

/-- The homomorphism $k[t]/(p) \otimes_k k[t]/(q) \to k[x, y]/(p(x), q(y))$ with `t ⊗ 1 ↦ x` and
`1 ⊗ t ↦ y`. -/
noncomputable def tensorQuotientToQuotient :
    (k[X] ⧸ Ideal.span {p}) ⊗[k] (k[X] ⧸ Ideal.span {q}) →ₐ[k]
      (MvPolynomial (Fin 2) k ⧸ idealPair p q) :=
  Algebra.TensorProduct.lift
    (Ideal.Quotient.liftₐ _ (aeval (Ideal.Quotient.mk _ (MvPolynomial.X 0))) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have h : aeval (Ideal.Quotient.mkₐ k (idealPair p q) (MvPolynomial.X 0)) p = 0 := by
        rw [aeval_algHom_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inl rfl))
      exact (map_mul _ _ _).trans ((congrArg (_ * ·) h).trans (mul_zero _)))
    (Ideal.Quotient.liftₐ _ (aeval (Ideal.Quotient.mk _ (MvPolynomial.X 1))) fun a ha ↦ by
      obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
      have h : aeval (Ideal.Quotient.mkₐ k (idealPair p q) (MvPolynomial.X 1)) q = 0 := by
        rw [aeval_algHom_apply]
        exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.subset_span (Or.inr rfl))
      exact (map_mul _ _ _).trans ((congrArg (_ * ·) h).trans (mul_zero _)))
    fun _ _ ↦ Commute.all _ _

/-- The homomorphism $k[x, y]/(p(x), q(y)) \to k[t]/(p) \otimes_k k[t]/(q)$ sends the class of $x$
to $t \otimes 1$. -/
@[simp]
lemma quotientToTensorQuotient_X_zero :
    quotientToTensorQuotient p q (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      Ideal.Quotient.mk _ X ⊗ₜ[k] 1 :=
  MvPolynomial.aeval_X _ _

/-- The homomorphism $k[x, y]/(p(x), q(y)) \to k[t]/(p) \otimes_k k[t]/(q)$ sends the class of $y$
to $1 \otimes t$. -/
@[simp]
lemma quotientToTensorQuotient_X_one :
    quotientToTensorQuotient p q (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
      1 ⊗ₜ[k] Ideal.Quotient.mk _ X :=
  MvPolynomial.aeval_X _ _

/-- The homomorphism $k[t]/(p) \otimes_k k[t]/(q) \to k[x, y]/(p(x), q(y))$ sends $t \otimes 1$ to
the class of $x$. -/
@[simp]
lemma tensorQuotientToQuotient_tmul_one :
    tensorQuotientToQuotient p q (Ideal.Quotient.mk _ X ⊗ₜ[k] 1) =
      Ideal.Quotient.mk _ (MvPolynomial.X 0) :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
    ((congrArg₂ (· * ·) (aeval_X _) (map_one _)).trans (mul_one _))

/-- The homomorphism $k[t]/(p) \otimes_k k[t]/(q) \to k[x, y]/(p(x), q(y))$ sends $1 \otimes t$ to
the class of $y$. -/
@[simp]
lemma tensorQuotientToQuotient_one_tmul :
    tensorQuotientToQuotient p q (1 ⊗ₜ[k] Ideal.Quotient.mk _ X) =
      Ideal.Quotient.mk _ (MvPolynomial.X 1) :=
  (Algebra.TensorProduct.lift_tmul _ _ _ _ _).trans
    ((congrArg₂ (· * ·) (map_one _) (aeval_X _)).trans (one_mul _))

/-- The isomorphism $k[x, y]/(p(x), q(y)) \cong k[t]/(p) \otimes_k k[t]/(q)$ with `x ↦ t ⊗ 1` and
`y ↦ 1 ⊗ t`. -/
noncomputable def quotientTensorQuotientEquiv :
    (MvPolynomial (Fin 2) k ⧸ idealPair p q) ≃ₐ[k] (k[X] ⧸ Ideal.span {p}) ⊗[k]
      (k[X] ⧸ Ideal.span {q}) :=
  AlgEquiv.ofAlgHom (quotientToTensorQuotient p q) (tensorQuotientToQuotient p q)
    (Algebra.TensorProduct.ext
      (Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext
        ((congrArg (quotientToTensorQuotient p q) (tensorQuotientToQuotient_tmul_one p q)).trans
          (quotientToTensorQuotient_X_zero p q))))
      (Ideal.Quotient.algHom_ext _ (Polynomial.algHom_ext
        ((congrArg (quotientToTensorQuotient p q) (tensorQuotientToQuotient_one_tmul p q)).trans
          (quotientToTensorQuotient_X_one p q)))))
    (Ideal.Quotient.algHom_ext _ (MvPolynomial.algHom_ext fun i ↦ by
      fin_cases i
      · exact (congrArg (tensorQuotientToQuotient p q) (quotientToTensorQuotient_X_zero p q)).trans
          (tensorQuotientToQuotient_tmul_one p q)
      · exact (congrArg (tensorQuotientToQuotient p q) (quotientToTensorQuotient_X_one p q)).trans
          (tensorQuotientToQuotient_one_tmul p q)))

/-- The isomorphism $k[x, y]/(p(x), q(y)) \cong k[t]/(p) \otimes_k k[t]/(q)$ sends the class of $x$
to $t \otimes 1$. -/
@[simp]
lemma quotientTensorQuotientEquiv_X_zero :
    quotientTensorQuotientEquiv p q (Ideal.Quotient.mk _ (MvPolynomial.X 0)) =
      Ideal.Quotient.mk _ X ⊗ₜ[k] 1 :=
  quotientToTensorQuotient_X_zero p q

/-- The isomorphism $k[x, y]/(p(x), q(y)) \cong k[t]/(p) \otimes_k k[t]/(q)$ sends the class of $y$
to $1 \otimes t$. -/
@[simp]
lemma quotientTensorQuotientEquiv_X_one :
    quotientTensorQuotientEquiv p q (Ideal.Quotient.mk _ (MvPolynomial.X 1)) =
      1 ⊗ₜ[k] Ideal.Quotient.mk _ X :=
  quotientToTensorQuotient_X_one p q

end Polynomial
