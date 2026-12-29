/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Data.Nat.Choose.Basic

/-!
# A lower bound for the binomial coefficients $\binom{n+c}{c}$

As a function of $n$, the binomial coefficient $\binom{n+c}{c}$ is at least $n^c/c!$.  The upper
bound $(n+1)^c$ is Mathlib's `Nat.choose_add_le_add_one_pow`.

## Main results

* `Nat.pow_le_factorial_mul_add_choose`: $n^c \le c!\,\binom{n+c}{c}$.

## Tags

binomial coefficient
-/

public section

namespace Nat

/-- $n^c \le c!\,\binom{n+c}{c}$. -/
theorem pow_le_factorial_mul_add_choose (n c : ℕ) :
    n ^ c ≤ c.factorial * (n + c).choose c := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left n.le_succ c).trans (Nat.pow_succ_le_ascFactorial (n + 1) c)

end Nat
