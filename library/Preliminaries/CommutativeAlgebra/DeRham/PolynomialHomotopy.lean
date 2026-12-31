/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DeRham/PolynomialHomotopy.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.RingTheory.Kaehler.Basic
public import Preliminaries.DividedPowerAlgebra.Crystalline.Differentials.Connection

/-!
# Evaluation of polynomials at zero

For the structure of an `A[X]`-algebra on `A` given by the evaluation at `0`, the structure map is
the evaluation at `0`.

## Main definitions

* `exteriorPower.mapTower`: the map `⋀[R]^n M → ⋀[S]^n N` induced by an `R`-linear map
  `M → N` into a module over an `R`-algebra `S`.
* `KaehlerDifferential.mapExteriorPower`: the induced map `Ω^p_{A/R} → Ω^p_{B/R}` for a tower
  `R → A → B`.

## References

* [Stacks 0FUI](https://stacks.math.columbia.edu/tag/0FUI), the Poincaré lemma
* [Stacks 0FKG](https://stacks.math.columbia.edu/tag/0FKG), the de Rham differentials
-/

@[expose] public section

open Polynomial

open scoped KaehlerDifferential TensorProduct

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

universe u

section Tower

variable (R A : Type u) [CommRing R] [CommRing A] [Algebra R A]

/-- `A` as an `A[X]`-algebra, through evaluation at `0`. -/
local instance algebraEvalZero : Algebra A[X] A := (evalRingHom (0 : A)).toAlgebra

/-- The structure map `A[X] → A` is evaluation at `0`. -/
theorem algebraMap_apply_eq_eval_zero (q : A[X]) : algebraMap A[X] A q = q.eval 0 := rfl

/-- The algebras `R → A[X] → A`, with `A[X] → A` evaluation at `0`, form a scalar tower. -/
local instance isScalarTowerEvalZero : IsScalarTower R A[X] A :=
  .of_algebraMap_eq fun r ↦ by
    simp [algebraMap_apply_eq_eval_zero, IsScalarTower.algebraMap_apply R A A[X]]

end Tower

end PolynomialDeRham
