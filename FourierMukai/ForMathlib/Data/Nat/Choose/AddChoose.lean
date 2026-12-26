/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bounds for the binomial coefficients $\binom{n+c}{c}$

As a function of $n$, the binomial coefficient $\binom{n+c}{c}$ lies between $n^c/c!$ and
$(n+1)^c$.

## Main results

* `Nat.add_choose_le_succ_pow`: $\binom{n+c}{c} \le (n+1)^c$.
* `Nat.pow_le_factorial_mul_add_choose`: $n^c \le c!\,\binom{n+c}{c}$.

## Tags

binomial coefficient
-/

public section

namespace Nat

/-- $\binom{n+c}{c} \le (n+1)^c$. -/
theorem add_choose_le_succ_pow (n c : ℕ) : (n + c).choose c ≤ (n + 1) ^ c := by
  induction c with
  | zero => simp
  | succ c ih =>
    have h := Nat.add_one_mul_choose_eq (n + c) c
    have hle : (n + c + 1) * (n + c).choose c ≤ (n + 1) ^ (c + 1) * (c + 1) :=
      calc (n + c + 1) * (n + c).choose c ≤ (n + 1) * (c + 1) * (n + 1) ^ c :=
            Nat.mul_le_mul (by nlinarith) ih
        _ = (n + 1) ^ (c + 1) * (c + 1) := by ring
    exact Nat.le_of_mul_le_mul_right (h ▸ hle) c.succ_pos

/-- $n^c \le c!\,\binom{n+c}{c}$. -/
theorem pow_le_factorial_mul_add_choose (n c : ℕ) :
    n ^ c ≤ c.factorial * (n + c).choose c := by
  rw [← Nat.ascFactorial_eq_factorial_mul_choose]
  exact (Nat.pow_le_pow_left n.le_succ c).trans (Nat.pow_succ_le_ascFactorial (n + 1) c)

end Nat
