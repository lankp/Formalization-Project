/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPolynomial/HomogeneousBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.LinearAlgebra.Finsupp.VectorSpace
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The monomial basis of the homogeneous polynomials of a given degree

Let `R` be a commutative ring, `σ` a type of variables and `n : ℕ`. A polynomial is homogeneous
of degree `n` exactly when every multidegree in its support has total degree `n`, which is
`MvPolynomial.homogeneousSubmodule_eq_finsupp_supported`. So the degree-`n` part of
`MvPolynomial σ R` is free on the degree-`n` monomials: a homogeneous polynomial is the sum of
its own terms, and the coefficients of that sum are its own coefficients.

The identification of the degree-`n` part with the finitely supported families of coefficients
indexed by the degree-`n` multidegrees is `MvPolynomial.homogeneousSubmoduleEquivFinsupp`, and
`MvPolynomial.basisHomogeneousSubmodule` is the resulting basis. Both are computed on monomials
below: the basis element at `e` is the monic monomial with exponents `e`, the family attached to
a homogeneous polynomial is its coefficient function, and the inverse equivalence sends
`Finsupp.single e r` to `r` times that monomial.

A family of coefficients assembles into a form in the other orientation,
`({e : σ →₀ ℕ // e.degree = n} →₀ R) ≃ₗ[R] homogeneousSubmodule σ R n`, which is
`(MvPolynomial.homogeneousSubmoduleEquivFinsupp σ R n).symm`; the lemmas below are stated on
that inverse, so they apply to it without unfolding anything.

When `σ` is finite the degree-`n` multidegrees form a finite set (`Finsupp.finite_of_degree_eq`,
used through Mathlib's `MvPolynomial.homogeneousSubmodule_fg`), so the degree-`n` part is then a
finite free module.

## Main definitions

* `MvPolynomial.homogeneousSubmoduleEquivFinsupp`: the degree-`n` homogeneous part is the module
  of finitely supported coefficient families indexed by the degree-`n` multidegrees.
* `MvPolynomial.basisHomogeneousSubmodule`: the monomial basis of the degree-`n` homogeneous
  part.

## Main results

* `MvPolynomial.homogeneousSubmoduleEquivFinsupp_apply` and
  `MvPolynomial.coe_homogeneousSubmoduleEquivFinsupp_symm_single`: the equivalence and its
  inverse on a coefficient and on a monomial.
* `MvPolynomial.coe_basisHomogeneousSubmodule_apply` and
  `MvPolynomial.repr_basisHomogeneousSubmodule`: the basis element at a multidegree, and the
  coordinates of a homogeneous polynomial.
* `MvPolynomial.instFreeHomogeneousSubmodule` and
  `MvPolynomial.instFiniteHomogeneousSubmodule`: the degree-`n` part is free, and finite when
  the variables are.
-/

@[expose] public section

namespace MvPolynomial

variable (σ R : Type*) [CommRing R] (n : ℕ)

/-- The degree-`n` homogeneous part of a polynomial ring is the module of finitely
supported families of coefficients indexed by the degree-`n` monomials. -/
@[sga "7 XXII 4.0"]
noncomputable def homogeneousSubmoduleEquivFinsupp :
    homogeneousSubmodule σ R n ≃ₗ[R] ({d : σ →₀ ℕ | d.degree = n} →₀ R) :=
  (LinearEquiv.ofEq _ _ (homogeneousSubmodule_eq_finsupp_supported σ R n)).trans
    (AddMonoidAlgebra.supportedEquivFinsupp {d : σ →₀ ℕ | d.degree = n})

/-- The monomial basis of the degree-`n` homogeneous part of a polynomial ring. -/
noncomputable def basisHomogeneousSubmodule :
    Module.Basis {d : σ →₀ ℕ | d.degree = n} R (homogeneousSubmodule σ R n) :=
  Finsupp.basisSingleOne.map (homogeneousSubmoduleEquivFinsupp σ R n).symm

/-- The degree-`n` homogeneous part of a polynomial ring is a free module. -/
instance instFreeHomogeneousSubmodule : Module.Free R (homogeneousSubmodule σ R n) :=
  Module.Free.of_basis (basisHomogeneousSubmodule σ R n)

/-- With finitely many variables, the degree-`n` homogeneous part of a polynomial ring is a
finite module. -/
instance instFiniteHomogeneousSubmodule [Finite σ] :
    Module.Finite R (homogeneousSubmodule σ R n) :=
  Module.Finite.iff_fg.2 (homogeneousSubmodule_fg σ R n)

variable {σ R n}

/-- The coefficient family attached to a homogeneous polynomial is its coefficient function. -/
@[simp]
theorem homogeneousSubmoduleEquivFinsupp_apply (p : homogeneousSubmodule σ R n)
    (d : {d : σ →₀ ℕ | d.degree = n}) :
    homogeneousSubmoduleEquivFinsupp σ R n p d = (p : MvPolynomial σ R).coeff d := rfl

/-- The polynomial attached to a single coefficient is a monomial. -/
@[simp, sga "7 XXII 4.0" "partial"]
theorem coe_homogeneousSubmoduleEquivFinsupp_symm_single
    (d : {d : σ →₀ ℕ | d.degree = n}) (r : R) :
    (((homogeneousSubmoduleEquivFinsupp σ R n).symm (Finsupp.single d r) :
        homogeneousSubmodule σ R n) : MvPolynomial σ R) = monomial (d : σ →₀ ℕ) r := by
  simp [homogeneousSubmoduleEquivFinsupp, AddMonoidAlgebra.supportedEquivFinsupp,
    ← single_eq_monomial, ← AddMonoidAlgebra.ofCoeff_single]

/-- **The monomial basis of the degree-`n` homogeneous part of a polynomial ring, evaluated at a
multidegree.** `MvPolynomial.basisHomogeneousSubmodule σ R n` is transported from the standard
basis of the finitely supported functions on the degree-`n` monomials, so its value at `d` is the
monic monomial with exponents `d`. -/
@[simp]
theorem coe_basisHomogeneousSubmodule_apply (d : {d : σ →₀ ℕ | d.degree = n}) :
    ((basisHomogeneousSubmodule σ R n d : homogeneousSubmodule σ R n) : MvPolynomial σ R) =
      monomial (d : σ →₀ ℕ) 1 := by
  simp [basisHomogeneousSubmodule]

end MvPolynomial
