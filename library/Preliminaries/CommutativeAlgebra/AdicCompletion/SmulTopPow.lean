/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/SmulTopPow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.Ideal.Quotient.Defs
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The submodule `Iⁿ • ⊤` of an algebra

Let `U` be an `R`-algebra and `I` an ideal of `R`.

## Main definitions

* `quotEquivMapPow`: the `R`-linear isomorphism `U ⧸ Iⁿ • ⊤ ≃ₗ[R] U ⧸ (IU)ⁿ`.

## Main results

* `smul_top_pow_eq_restrictScalars`: the submodule `Iⁿ • ⊤` of `U` is the ideal `(IU)ⁿ`.
-/

@[expose] public section

/-- `Iⁿ • (⊤ : Submodule R U)` is the ideal `(IU)ⁿ` of `U`, read as an `R`-submodule. -/
@[ega "0 1.0.4" "commutative B and M = B"]
theorem smul_top_pow_eq_restrictScalars {R : Type*} [CommRing R] (I : Ideal R)
    (U : Type*) [CommRing U] [Algebra R U] (n : ℕ) :
    (I ^ n • (⊤ : Submodule R U)) =
      (((I.map (algebraMap R U)) ^ n • (⊤ : Ideal U)).restrictScalars R) := by
  rw [Ideal.smul_top_eq_map, Ideal.smul_eq_mul, Ideal.mul_top, ← Ideal.map_pow]

/-- The `R`-linear equivalence `U ⧸ Iⁿ • ⊤ ≃ₗ[R] U ⧸ (IU)ⁿ` sending the class of `x` to the
class of `x`. -/
def quotEquivMapPow {R : Type*} [CommRing R] (I : Ideal R) (U : Type*) [CommRing U]
    [Algebra R U] (n : ℕ) :
    (U ⧸ (I ^ n • (⊤ : Submodule R U))) ≃ₗ[R]
      (U ⧸ ((I.map (algebraMap R U)) ^ n • (⊤ : Ideal U))) :=
  (Submodule.quotEquivOfEq _ _ (smul_top_pow_eq_restrictScalars I U n)).trans
    (Submodule.Quotient.restrictScalarsEquiv R _)
