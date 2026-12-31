/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/LinearAlgebra/SymmetricPower/MonomialBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.SymmetricPower.FreePresentation

/-!
# The monomial basis of a symmetric power

## Main results

* `SymPow.coe_symmetricPowerEquivHomogeneousSubmodule_apply`: the comparison with homogeneous
  polynomials is `SymmetricAlgebra.equivMvPolynomial` on elements.
* `SymPow.coe_basisSymmetricPower_apply`: the basis element of exponent `d` is `∏ i, ι (b i) ^ d i`.

## References

* [Stacks Project, Tag 00DN](https://stacks.math.columbia.edu/tag/00DN)
* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
-/

@[expose] public section

namespace Finsupp

/-- The product of the images of `Finsupp.toMultiset` under `g` is the product of the powers of the
`g i`. -/
theorem prod_map_toMultiset {κ : Type*} {β : Type*} [CommMonoid β] (d : κ →₀ ℕ) (g : κ → β) :
    (d.toMultiset.map g).prod = d.prod fun i e ↦ g i ^ e := by
  rw [toMultiset_map, prod_toMultiset,
    prod_mapDomain_index (h := fun (x : β) (e : ℕ) ↦ x ^ e) (fun _ ↦ pow_zero _)
      fun _ _ _ ↦ pow_add _ _ _]

end Finsupp

namespace MvPolynomial

variable (σ R : Type*) [CommRing R] (n : ℕ)

/-- A constant is homogeneous of degree `0`. -/
theorem C_mem_homogeneousSubmodule_zero (r : R) :
    (C r : MvPolynomial σ R) ∈ homogeneousSubmodule σ R 0 :=
  (mem_homogeneousSubmodule _ _).2 (isHomogeneous_C _ _)

end MvPolynomial

namespace SymPow

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- The comparison of `Symⁿ(M)` with homogeneous polynomials is `SymmetricAlgebra.equivMvPolynomial`
on elements. -/
theorem coe_symmetricPowerEquivHomogeneousSubmodule_apply {κ : Type*} (b : Module.Basis κ R M)
    (n : ℕ) (x : symmetricPower n R M) :
    ((symmetricPowerEquivHomogeneousSubmodule b n x :
        MvPolynomial.homogeneousSubmodule κ R n) : MvPolynomial κ R) =
      SymmetricAlgebra.equivMvPolynomial b (x : SymmetricAlgebra R M) :=
  rfl

/-- In degree `0` the inverse comparison sends the constant polynomial `C r` to `r • 1`. -/
theorem coe_symmetricPowerEquivHomogeneousSubmodule_symm_C {κ : Type*} (b : Module.Basis κ R M)
    (r : R) :
    (((symmetricPowerEquivHomogeneousSubmodule b 0).symm
          ⟨MvPolynomial.C r, MvPolynomial.C_mem_homogeneousSubmodule_zero κ R r⟩ :
        symmetricPower 0 R M) : SymmetricAlgebra R M) = r • 1 := by
  have h := coe_symmetricPowerEquivHomogeneousSubmodule_apply b 0
    ((symmetricPowerEquivHomogeneousSubmodule b 0).symm
      ⟨MvPolynomial.C r, MvPolynomial.C_mem_homogeneousSubmodule_zero κ R r⟩)
  rw [LinearEquiv.apply_symm_apply] at h
  refine (SymmetricAlgebra.equivMvPolynomial b).injective ?_
  rw [← h]
  change (MvPolynomial.C r : MvPolynomial κ R) = _
  rw [map_smul, map_one, ← Algebra.algebraMap_eq_smul_one, MvPolynomial.algebraMap_eq]

/-- The basis element of `Symⁿ(M)` of exponent `d` is the monomial
`∏ i ∈ d.support, ι (b i) ^ d i`. -/
theorem coe_basisSymmetricPower_apply {κ : Type*} (b : Module.Basis κ R M) (n : ℕ)
    (d : {d : κ →₀ ℕ | d.degree = n}) :
    ((basisSymmetricPower b n d : symmetricPower n R M) : SymmetricAlgebra R M) =
      ∏ i ∈ (d : κ →₀ ℕ).support, SymmetricAlgebra.ι R M (b i) ^ (d : κ →₀ ℕ) i := by
  refine (SymmetricAlgebra.equivMvPolynomial b).injective ?_
  rw [map_prod]
  simp only [map_pow, SymmetricAlgebra.equivMvPolynomial_ι_apply,
    MvPolynomial.prod_X_pow_eq_monomial]
  rw [← coe_symmetricPowerEquivHomogeneousSubmodule_apply b n, basisSymmetricPower,
    Module.Basis.map_apply, LinearEquiv.apply_symm_apply,
    MvPolynomial.coe_basisHomogeneousSubmodule_apply]

end SymPow
