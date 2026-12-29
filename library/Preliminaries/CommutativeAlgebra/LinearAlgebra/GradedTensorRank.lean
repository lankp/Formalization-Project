/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Dimension.Constructions
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.DirectSum.Basis
public import Mathlib.LinearAlgebra.DirectSum.Finite
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.PowerSeries.Basic
public import Mathlib.RingTheory.TensorProduct.Finite

/-!
# The rank series of a graded tensor product

For two families $M=(M_n)_{n\ge0}$, $N=(N_n)_{n\ge0}$ of modules over a commutative ring `k`, the
piece of degree `n` of the graded tensor product is $\bigoplus_{i+j=n}M_i\otimes_kN_j$.  If the
modules are finite and free, the series $\sum_n\operatorname{rank}_k(M_n)t^n$ is multiplicative.

## Main definitions

* `GradedModule.tensorPiece`: the pieces of the graded tensor product.
* `GradedModule.rankSeries`: the series of the ranks.

## Main results

* `GradedModule.rankSeries_tensorPiece`: the series of a graded tensor product is the product.
* `GradedModule.tensorPieceBaseChange`: the graded tensor product commutes with base change.

## Tags

graded module, tensor product, Hilbert series
-/

@[expose] public section

universe u v w

open DirectSum TensorProduct Finset

namespace GradedModule

section

variable (k : Type u) [CommRing k] (M N : ℕ → Type v) [∀ n, AddCommGroup (M n)]
  [∀ n, Module k (M n)] [∀ n, AddCommGroup (N n)] [∀ n, Module k (N n)]

/-- The piece of degree `n` of the graded tensor product: $\bigoplus_{i+j=n}M_i\otimes_kN_j$.  An
abbreviation, so that the module structure of a direct sum applies. -/
abbrev tensorPiece (n : ℕ) : Type v :=
  ⨁ p : antidiagonal n, M p.1.1 ⊗[k] N p.1.2

/-- The series $\sum_n\operatorname{rank}_k(M_n)t^n$. -/
noncomputable def rankSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Module.finrank k (M n) : ℤ)

/-- The coefficient of $t^n$ in the rank series of a family $(M_n)_{n \geq 0}$ of modules over `k`
is the rank of $M_n$. -/
@[simp]
theorem coeff_rankSeries (n : ℕ) :
    PowerSeries.coeff n (rankSeries k M) = Module.finrank k (M n) :=
  PowerSeries.coeff_mk _ _

/-- The rank series of a graded tensor product is the product of the rank series. -/
theorem rankSeries_tensorPiece [Nontrivial k] [∀ n, Module.Free k (M n)]
    [∀ n, Module.Finite k (M n)] [∀ n, Module.Free k (N n)] [∀ n, Module.Finite k (N n)] :
    rankSeries k (tensorPiece k M N) = rankSeries k M * rankSeries k N := by
  ext n
  rw [coeff_rankSeries, PowerSeries.coeff_mul, Module.finrank_directSum]
  simp only [coeff_rankSeries, Module.finrank_tensorProduct]
  push_cast
  exact Finset.sum_coe_sort (antidiagonal n)
    fun p ↦ (Module.finrank k (M p.1) : ℤ) * Module.finrank k (N p.2)

end

section BaseChange

variable (R : Type u) [CommRing R] (k : Type w) [CommRing k] [Algebra R k] (M N : ℕ → Type v)
  [∀ n, AddCommGroup (M n)] [∀ n, Module R (M n)] [∀ n, AddCommGroup (N n)] [∀ n, Module R (N n)]

/-- The graded tensor product commutes with base change. -/
noncomputable def tensorPieceBaseChange (n : ℕ) : k ⊗[R] tensorPiece R M N n ≃ₗ[k]
    tensorPiece k (fun n ↦ k ⊗[R] M n) (fun n ↦ k ⊗[R] N n) n :=
  (TensorProduct.directSumRight R k k fun p : antidiagonal n ↦ M p.1.1 ⊗[R] N p.1.2).trans
    (DirectSum.congrLinearEquiv fun p ↦
      AlgebraTensorModule.distribBaseChange R k (M p.1.1) (N p.1.2))

end BaseChange

end GradedModule
