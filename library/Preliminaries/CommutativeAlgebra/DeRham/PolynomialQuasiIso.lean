/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DeRham/PolynomialQuasiIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import Preliminaries.CommutativeAlgebra.ExteriorPower.BaseChange
public import Preliminaries.CommutativeAlgebra.ExteriorPower.Koszul
import Preliminaries.Tags.StacksAttribute

/-!
# The Poincaré lemma for a polynomial algebra

Let `R` be a commutative ring and `A` an `R`-algebra containing `ℚ`.  This file proves that the
inclusion of de Rham complexes `Ω^•_{A/R} → Ω^•_{A[X]/R}` is a homotopy equivalence, with
homotopy inverse the map induced by evaluation at `0`.

The proof is the classical one.  The degree-one decomposition
`Ω[A[X]⁄R] ≅ (A[X] ⊗_A Ω[A⁄R]) ⊕ A[X] dX` of `PolynomialDeRham.kaehlerProdEquiv`, the splitting
of the exterior powers of a module with a free rank-one summand, and the compatibility of
exterior powers with base change combine into
`Ω^{p+1}_{A[X]/R} ≅ (A[X] ⊗_A Ω^{p+1}_{A/R}) ⊕ (A[X] dX ⊗_A Ω^p_{A/R})`.
A form of degree `p + 1` is therefore uniquely `g ω + dX ∧ (g' ω')`, evaluation at `0` sends it
to `g(0) ω`, and the homotopy sends it to `(∫ g') ω'`, where `∫` is the antiderivative
`Polynomial.integral`.  The homotopy identity then comes down to `∫ (dg/dX) = g - g(0)`.

## Main definitions

* `exteriorPower.mapEquiv`: the exterior power of a linear equivalence.

## Implementation notes

The homotopy operator is not `A[X]`-linear, so it cannot be produced by `exteriorPower.map`.
It is assembled from the three `A[X]`-linear halves of the decomposition — the contraction
`exteriorPower.contraction (PolynomialDeRham.pderivX R A)` against the `dX`-component, the
exterior power `PolynomialDeRham.coeffProjPow` of the coefficient component, and the exterior
power `PolynomialDeRham.mapBaseChangePow` of the base-change inclusion — conjugating
`Polynomial.integral` by `ExteriorAlgebra.exteriorPowerBaseChange` in between.

The properties of `PolynomialDeRham.integralPow` are proved before the local `Algebra A[X] A`
instance of evaluation at `0` is enabled: with that instance `A[X] ⊗_A Ω[A⁄R]` carries two
`A[X]`-actions and the elementary rewrites for the tensor product no longer apply.

## References

* [Stacks 0FUI](https://stacks.math.columbia.edu/tag/0FUI), the Poincaré lemma
-/

open CategoryTheory Function Polynomial

open scoped TensorProduct

@[expose] public section

noncomputable section

universe u

namespace exteriorPower

section WedgeLeft

variable {R : Type*} [CommRing R] {M N : Type*} [AddCommGroup M] [Module R M]
  [AddCommGroup N] [Module R N]

/-- The exterior power of a linear equivalence. -/
def mapEquiv (e : M ≃ₗ[R] N) (n : ℕ) : ⋀[R]^n M ≃ₗ[R] ⋀[R]^n N :=
  LinearEquiv.ofLinearMap (map n e.toLinearMap) (map n e.symm.toLinearMap)
    (by rw [← map_comp]; simp) (by rw [← map_comp]; simp)

/-- `exteriorPower.mapEquiv e n` acts as `exteriorPower.map n e`. -/
@[simp]
theorem mapEquiv_apply (e : M ≃ₗ[R] N) (n : ℕ) (x : ↥(⋀[R]^n M)) :
    mapEquiv e n x = map n e.toLinearMap x := rfl

/-- The inverse of `exteriorPower.mapEquiv e n` acts as `exteriorPower.map n e.symm`. -/
@[simp]
theorem mapEquiv_symm_apply (e : M ≃ₗ[R] N) (n : ℕ) (y : ↥(⋀[R]^n N)) :
    (mapEquiv e n).symm y = map n e.symm.toLinearMap y := rfl

end WedgeLeft

end exteriorPower
