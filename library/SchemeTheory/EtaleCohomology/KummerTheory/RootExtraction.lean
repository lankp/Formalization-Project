/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/KummerTheory/RootExtraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.Separable
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldColimit

/-!
# Étale extraction of roots of units

For a commutative ring `A`, a natural number `n` which is invertible in `A`, and a unit `u` of
`A`, the algebra `A[X]/(Xⁿ - u)` is étale over `A`, free of rank `n` as an `A`-module, surjective
on prime spectra, and contains an `n`-th root of `u` which is itself a unit.

## Main results

* `DCAG.Kummer.etale_adjoinRoot_unit`: `A[X]/(Xⁿ - u)` is étale over `A` when `n` is
  invertible in `A`.

## References

* [Stacks Project, Tag 03PL](https://stacks.math.columbia.edu/tag/03PL)
* [Stacks Project, Tag 09E0](https://stacks.math.columbia.edu/tag/09E0)
-/

@[expose] public noncomputable section

open Polynomial

universe u

namespace DCAG.Kummer

variable {A : Type u} [CommRing A] {n : ℕ}

/-- The polynomial `Xⁿ - u` is monic for `n ≠ 0`. -/
theorem monic_X_pow_sub_C_unit (hn : n ≠ 0) (v : Aˣ) : (X ^ n - C (v : A)).Monic :=
  monic_X_pow_sub_C (v : A) hn

/-- The derivative of `Xⁿ - u` becomes a unit in `A[X]/(Xⁿ - u)` when `n` is invertible in
`A`. -/
theorem isUnit_mk_derivative_X_pow_sub_C_unit (hn : IsUnit (n : A)) (v : Aˣ) :
    IsUnit (AdjoinRoot.mk (X ^ n - C (v : A)) (derivative (X ^ n - C (v : A)))) := by
  obtain ⟨a, b, hab⟩ := separable_X_pow_sub_C_unit v hn
  have h := congrArg (AdjoinRoot.mk (X ^ n - C (v : A))) hab
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h
  exact ⟨⟨_, AdjoinRoot.mk _ b, by rwa [mul_comm], h⟩, rfl⟩

/-- For `n` invertible in `A` and `u` a unit of `A`, the algebra `A[X]/(Xⁿ - u)` is étale over
`A`. -/
theorem etale_adjoinRoot_unit (hn : IsUnit (n : A)) (hn0 : n ≠ 0) (v : Aˣ) :
    Algebra.Etale A (AdjoinRoot (X ^ n - C (v : A))) :=
  DCAG.Etale.ResidueFieldColimit.etale_adjoinRoot (monic_X_pow_sub_C_unit hn0 v)
    (isUnit_mk_derivative_X_pow_sub_C_unit hn v)

end DCAG.Kummer

end
