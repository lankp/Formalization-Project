/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/DifferentialGraded/Sign.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Ring.NegOnePow

/-!
# The sign `(-1)^n` in a ring, for an integer `n`

This is the image in a ring of Mathlib's `Int.negOnePow n : ℤˣ`.
-/

@[expose] public section

namespace DifferentialGraded

universe u

/-- The sign `(-1)^n` for an integer exponent `n`, as an element of a ring. -/
def gradedSign (R : Type u) [Ring R] (n : ℤ) : R := (-1 : R) ^ n.natAbs

variable {R : Type u} [Ring R]

/-- The image of `Int.negOnePow n` in a ring `R` is `gradedSign R n`. -/
@[simp] theorem intCast_negOnePow (n : ℤ) : ((n.negOnePow : ℤ) : R) = gradedSign R n :=
  Int.coe_negOnePow R n

/-- The sign with exponent zero is `1`. -/
@[simp] theorem gradedSign_zero : gradedSign R 0 = 1 := by simp [gradedSign]

/-- The sign of a sum of exponents is the product of the signs: `(-1)^(m+n) = (-1)^m (-1)^n`. -/
theorem gradedSign_add (m n : ℤ) :
    gradedSign R (m + n) = gradedSign R m * gradedSign R n := by
  simp only [← intCast_negOnePow, Int.negOnePow_add, Units.val_mul, Int.cast_mul]

/-- Increasing the exponent by one negates the sign: `(-1)^(n+1) = -(-1)^n`. -/
theorem gradedSign_succ (n : ℤ) : gradedSign R (n + 1) = -gradedSign R n := by
  rw [gradedSign_add]; simp [gradedSign]

end DifferentialGraded
