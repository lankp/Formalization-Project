/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/FieldTheory/RatFuncIntDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.FieldTheory.RatFunc.Degree

/-!
# The degree of a power of a rational function

## Main results

* `DCAG.ratFunc_intDegree_pow`: `(x ^ n).intDegree = n * x.intDegree`.
-/

@[expose] public section

namespace DCAG

/-- The integer degree of a rational function multiplies by `n` on `n`-th powers. -/
theorem ratFunc_intDegree_pow {k : Type*} [Field k] (x : RatFunc k) (n : ℕ) :
    (x ^ n).intDegree = n * x.intDegree := by
  rcases eq_or_ne x 0 with rfl | hx
  · cases n <;> simp
  · induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, RatFunc.intDegree_mul (pow_ne_zero _ hx) hx, ih]
      push_cast
      ring

end DCAG
