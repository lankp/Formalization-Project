/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/KummerTheory/RootExtraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Polynomial.Eval.Irreducible
public import Mathlib.Algebra.RingQuot
public import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Preliminaries.CommutativeAlgebra.Etale.ResidueFieldColimit
public import Preliminaries.CommutativeAlgebra.Flat.LocalConstruction
public import Preliminaries.Tags.StacksAttribute

/-!
# Roots of units are étale

## Main results

* `DCAG.Kummer.etale_adjoinRoot_unit`: the algebra `A[X]/(X ^ n - v)` is étale for units `n` and
  `v`.

## References

* [Stacks Project, Tag 03PL](https://stacks.math.columbia.edu/tag/03PL)
-/

@[expose] public noncomputable section

open Polynomial

universe u

namespace DCAG.Kummer

variable {A : Type u} [CommRing A] {n : ℕ}

/-- The polynomial `X ^ n - v` is monic for `n ≠ 0`. -/
theorem monic_X_pow_sub_C_unit (hn : n ≠ 0) (v : Aˣ) : (X ^ n - C (v : A)).Monic :=
  monic_X_pow_sub_C (v : A) hn

/-- If `n` and `v` are units of `A`, then the derivative of `X ^ n - v` is a unit in `A[X]/(X ^ n -
v)`. -/
theorem isUnit_mk_derivative_X_pow_sub_C_unit (hn : IsUnit (n : A)) (v : Aˣ) :
    IsUnit (AdjoinRoot.mk (X ^ n - C (v : A)) (derivative (X ^ n - C (v : A)))) := by
  obtain ⟨a, b, hab⟩ := separable_X_pow_sub_C_unit v hn
  have h := congrArg (AdjoinRoot.mk (X ^ n - C (v : A))) hab
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, zero_add, map_one] at h
  exact ⟨⟨_, AdjoinRoot.mk _ b, by rwa [mul_comm], h⟩, rfl⟩

/-- If `n` and `v` are units of `A`, then `A[X]/(X ^ n - v)` is an étale `A`-algebra. -/
theorem etale_adjoinRoot_unit (hn : IsUnit (n : A)) (hn0 : n ≠ 0) (v : Aˣ) :
    Algebra.Etale A (AdjoinRoot (X ^ n - C (v : A))) :=
  DCAG.Etale.ResidueFieldColimit.etale_adjoinRoot (monic_X_pow_sub_C_unit hn0 v)
    (isUnit_mk_derivative_X_pow_sub_C_unit hn v)

end DCAG.Kummer
