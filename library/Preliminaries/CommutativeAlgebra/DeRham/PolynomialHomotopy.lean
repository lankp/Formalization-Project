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
public import Preliminaries.DividedPowerAlgebra.Crystalline.Differentials.Connection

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

## Main definitions

* `exteriorPower.mapTower`: the map `⋀[R]^n M → ⋀[S]^n N` induced by an `R`-linear map
  `M → N` into a module over an `R`-algebra `S`.
* `KaehlerDifferential.mapExteriorPower`: the induced map `Ω^p_{A/R} → Ω^p_{B/R}` for a tower
  `R → A → B`.

## References

* [Stacks 0FUI](https://stacks.math.columbia.edu/tag/0FUI), the Poincaré lemma
* [Stacks 0FKG](https://stacks.math.columbia.edu/tag/0FKG), the de Rham differentials
-/

open CategoryTheory Polynomial

open scoped TensorProduct

@[expose] public section

noncomputable section

namespace exteriorPower

variable {R S M N : Type*} [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] [Module S N]
  [IsScalarTower R S N]

/-- The map `⋀[R]^n M → ⋀[S]^n N` induced by an `R`-linear map `f : M → N` into a module `N`
over an `R`-algebra `S`.  Unlike `exteriorPower.map` the two exterior powers are taken over
different rings; the map is `R`-linear only. -/
def mapTower (n : ℕ) (f : M →ₗ[R] N) : ⋀[R]^n M →ₗ[R] ⋀[S]^n N :=
  alternatingMapLinearEquiv
    (({ (ιMulti S n (M := N)).toMultilinearMap.restrictScalars R with
        map_eq_zero_of_eq' := fun v _ _ h hij ↦ (ιMulti S n).map_eq_zero_of_eq v h hij } :
      N [⋀^Fin n]→ₗ[R] ⋀[S]^n N).compLinearMap f)

/-- `exteriorPower.mapTower` sends `v₁ ∧ ⋯ ∧ vₙ` to `f v₁ ∧ ⋯ ∧ f vₙ`. -/
@[simp]
theorem mapTower_ιMulti (n : ℕ) (f : M →ₗ[R] N) (v : Fin n → M) :
    mapTower n f (ιMulti R n v) = ιMulti S n fun i ↦ f (v i) :=
  alternatingMapLinearEquiv_apply_ιMulti _ _

end exteriorPower

namespace KaehlerDifferential

universe u

variable (R A B : Type u) [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
  [Algebra A B] [IsScalarTower R A B]

/-- The map `Ω^p_{A/R} → Ω^p_{B/R}` induced by a tower of `R`-algebras `A → B`: the `p`-th
exterior power of `KaehlerDifferential.map R R A B`, taken over `A` on the source and over `B`
on the target. -/
def mapExteriorPower (p : ℕ) : ⋀[A]^p (Ω[A⁄R]) →ₗ[A] ⋀[B]^p (Ω[B⁄R]) :=
  exteriorPower.mapTower p (map R R A B)

/-- `KaehlerDifferential.mapExteriorPower` sends `ω₁ ∧ ⋯ ∧ ω_p` to the wedge product of the
images of the `ωᵢ` under `KaehlerDifferential.map R R A B`. -/
@[simp]
theorem mapExteriorPower_ιMulti (p : ℕ) (ω : Fin p → Ω[A⁄R]) :
    mapExteriorPower R A B p (exteriorPower.ιMulti A p ω) =
      exteriorPower.ιMulti B p fun i ↦ map R R A B (ω i) :=
  exteriorPower.mapTower_ιMulti _ _ _

end KaehlerDifferential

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
