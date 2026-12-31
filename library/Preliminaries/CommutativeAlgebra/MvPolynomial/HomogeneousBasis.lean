/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPolynomial/HomogeneousBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The monomial basis of the homogeneous polynomials of a given degree

## Main definitions

* `MvPolynomial.homogeneousSubmoduleEquivFinsupp`: homogeneous polynomials of degree `n` are the
  finitely supported families of coefficients indexed by the exponents of degree `n`.
* `MvPolynomial.basisHomogeneousSubmodule`: the basis of monomials.

## Main results

* `MvPolynomial.instFreeHomogeneousSubmodule`, `MvPolynomial.instFiniteHomogeneousSubmodule`: the
  module of homogeneous polynomials of degree `n` is free, and finite if there are finitely many
  variables.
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

/-- The polynomial attached to a single coefficient is a monomial. See also [SGA, 7 XXII 4.0]. -/
@[simp]
theorem coe_homogeneousSubmoduleEquivFinsupp_symm_single
    (d : {d : σ →₀ ℕ | d.degree = n}) (r : R) :
    (((homogeneousSubmoduleEquivFinsupp σ R n).symm (Finsupp.single d r) :
        homogeneousSubmodule σ R n) : MvPolynomial σ R) = monomial (d : σ →₀ ℕ) r := by
  simp [homogeneousSubmoduleEquivFinsupp, AddMonoidAlgebra.supportedEquivFinsupp,
    ← single_eq_monomial, ← AddMonoidAlgebra.ofCoeff_single]

/-- `MvPolynomial.basisHomogeneousSubmodule σ R n` is transported from the standard basis of the
finitely supported functions on the degree-`n` monomials, so its value at `d` is the monic monomial
with exponents `d`. -/
@[simp]
theorem coe_basisHomogeneousSubmodule_apply (d : {d : σ →₀ ℕ | d.degree = n}) :
    ((basisHomogeneousSubmodule σ R n d : homogeneousSubmodule σ R n) : MvPolynomial σ R) =
      monomial (d : σ →₀ ℕ) 1 := by
  simp [basisHomogeneousSubmodule]

end MvPolynomial
