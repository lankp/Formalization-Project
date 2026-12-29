/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DeRham/PolynomialHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.Rat
public import Mathlib.Algebra.Polynomial.Derivation
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Kaehler.Polynomial
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Homology.HomologicalComplex
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.DeRham.Basic

/-!
# Integration of polynomials, and the de Rham complex of a polynomial algebra

Let `R` be a commutative ring and `A` an `R`-algebra.  The algebraic Poincaré lemma in one
variable asserts that the inclusion `Ω^•_{A/R} → Ω^•_{A[X]/R}` is a homotopy equivalence when
`R` contains `ℚ`: a homotopy inverse sends `g ω + g' dX ∧ ω'` to `g(0) ω`, and the homotopy sends
`g ω + g' dX ∧ ω'` to `(∫ g') ω'`, where `∫ g'` is the antiderivative of `g'` with vanishing
constant term.  This file provides the affine ingredients of that statement.

The first is the antiderivative itself.  Over a `ℚ`-algebra `A` the derivative `A[X] → A[X]` has
a unique `A`-linear section whose values have vanishing constant term, namely
`∑ aₙ Xⁿ ↦ ∑ (n + 1)⁻¹ aₙ X^{n+1}`; this is `Polynomial.integral`.

The second is the functoriality of the de Rham complex in the algebra variable.  For a tower
`R → A → B` the map `KaehlerDifferential.map R R A B` on differentials induces a map of de Rham
complexes `Ω^•_{A/R} → Ω^•_{B/R}`.  Applied to `A → A[X]` and to evaluation at `0`,
`A[X] → A`, it produces the inclusion and the candidate homotopy inverse of the Poincaré lemma,
and the two compose to the identity on `Ω^•_{A/R}`.

The third is the degree-one case of the decomposition that makes the homotopy writable, namely
`Ω[A[X]⁄R] ≅ (A[X] ⊗_A Ω[A⁄R]) ⊕ A[X] dX`.  The projection onto the second summand is the
`dX`-component `PolynomialDeRham.pderivX`; the projection onto the first is the lift to
`Ω[A[X]⁄R]` of the derivation `∑ aᵢ Xⁱ ↦ ∑ Xⁱ ⊗ d aᵢ` that differentiates the coefficients.
Mathlib's `KaehlerDifferential.mapBaseChange` is the inclusion of the first summand, and the
exact sequence `A[X] ⊗_A Ω[A⁄R] → Ω[A[X]⁄R] → Ω[A[X]⁄A] → 0` is therefore split.

The fourth is the cohomology of the *relative* de Rham complex `Ω^•_{A[X]/A}` of a `ℚ`-algebra
`A`:  it is `A` in degree `0` and vanishes in positive degrees.  Here `Ω[A[X]⁄A] ≅ A[X]` is free
of rank one on `dX`, so the exterior powers vanish above degree one, the degree-zero differential
is `Polynomial.derivative` and the computation is exactly `Polynomial.integral` together with
`Polynomial.eq_C_coeff_zero_of_derivative_eq_zero`.

## References

* [Stacks 0FUI](https://stacks.math.columbia.edu/tag/0FUI), the Poincaré lemma
* [Stacks 0FKG](https://stacks.math.columbia.edu/tag/0FKG), the de Rham differentials
-/

open CategoryTheory Polynomial

open scoped TensorProduct

@[expose] public section

noncomputable section

namespace PolynomialDeRham

open KaehlerDifferential

universe u

section Tower

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- `A` as an `A[X]`-algebra, through evaluation at `0`. -/
local instance algebraEvalZero : Algebra A[X] A := (evalRingHom (0 : A)).toAlgebra

/-- The structure map `A[X] → A` is evaluation at `0`. -/
theorem algebraMap_polynomial_apply (q : A[X]) : algebraMap A[X] A q = q.eval 0 := rfl

/-- The algebras `R → A[X] → A`, with `A[X] → A` evaluation at `0`, form a scalar tower. -/
local instance isScalarTowerEvalZero : IsScalarTower R A[X] A :=
  .of_algebraMap_eq fun r ↦ by
    simp [algebraMap_polynomial_apply, IsScalarTower.algebraMap_apply R A A[X]]

end Tower

end PolynomialDeRham
