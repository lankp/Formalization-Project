/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/WeierstrassCubicPoles.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, texts, imports.
-/
module

public import Mathlib.Algebra.DualNumber
public import Mathlib.RingTheory.PowerSeries.Basic

/-!
# Truncation of power series to first order

## Main definitions

* `PowerSeries.toDualNumber`: the ring homomorphism $R[[X]] \to R[\varepsilon]$ with
  $X \mapsto \varepsilon$.
-/

@[expose] public noncomputable section

namespace PowerSeries

variable {R : Type*} [CommRing R]

/-- The truncation `R⟦X⟧ → R[ε]`, `X ↦ ε`. -/
def toDualNumber : PowerSeries R →+* DualNumber R where
  toFun f := TrivSqZeroExt.inl (constantCoeff f) + TrivSqZeroExt.inr (coeff 1 f)
  map_one' := by simp [coeff_one]
  map_mul' f g := by
    refine TrivSqZeroExt.ext ?_ ?_
    · simp
    · simp [coeff_mul, Finset.Nat.antidiagonal_succ]
  map_zero' := by simp
  map_add' f g := by
    refine TrivSqZeroExt.ext ?_ ?_ <;> simp

/-- The real part of the truncation of `f` is the constant coefficient of `f`. -/
@[simp] theorem fst_toDualNumber (f : PowerSeries R) : (toDualNumber f).fst = constantCoeff f := by
  simp [toDualNumber]

/-- The coefficient of `ε` in the truncation of `f` is the coefficient of `X` in `f`. -/
@[simp] theorem snd_toDualNumber (f : PowerSeries R) : (toDualNumber f).snd = coeff 1 f := by
  simp [toDualNumber]

end PowerSeries
