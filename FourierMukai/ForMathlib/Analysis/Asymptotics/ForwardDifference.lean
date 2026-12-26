/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Analysis.Asymptotics.Arith
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Analysis.Asymptotics.SpecificAsymptotics

/-!
# Sequences whose first differences grow polynomially

A real sequence whose first differences are $O(m^d)$ is $O(m^{d+1})$.

## Main results

* `Asymptotics.isBigO_pow_succ_of_isBigO_sub`: if $f(m+1) - f(m) = O(m^d)$ as $m \to \infty$,
  then $f(m) = O(m^{d+1})$.
* `Asymptotics.isBigO_pow_succ_of_le_add`: if $a \geq 0$ and $a(m+1) \leq a(m) + c(m)$ with
  $c(m) = O(m^d)$, then $a(m) = O(m^{d+1})$.
* `Asymptotics.IsBigO.natCast_of_le_add`: a sequence of natural numbers bounded by a sum of two
  $O(g)$ sequences is $O(g)$.

## Tags

asymptotics, forward difference, polynomial growth
-/

public section

namespace Asymptotics

open Filter

/-- A bound $|f(m+1) - f(m)| \leq C m^d$ for $m \geq N$ gives $|f(m)| \leq |f(N)| + C m^{d+1}$
for $m \geq N$. -/
theorem abs_le_add_mul_pow_succ_of_abs_sub_le {f : ℕ → ℝ} {d N : ℕ} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ m, N ≤ m → |f (m + 1) - f m| ≤ C * (m : ℝ) ^ d) (m : ℕ) (hm : N ≤ m) :
    |f m| ≤ |f N| + C * (m : ℝ) ^ (d + 1) := by
  induction m, hm using Nat.le_induction with
  | base => exact le_add_of_nonneg_right (by positivity)
  | succ m hm ih =>
    have hpow : (m : ℝ) ^ (d + 1) + (m : ℝ) ^ d ≤ ((m + 1 : ℕ) : ℝ) ^ (d + 1) := by
      have h1 : (m : ℝ) ^ d ≤ ((m : ℝ) + 1) ^ d := pow_le_pow_left₀ (by positivity) (by simp) d
      have h2 : ((m : ℝ) + 1) * (m : ℝ) ^ d ≤ ((m : ℝ) + 1) * ((m : ℝ) + 1) ^ d :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
      push_cast
      rw [pow_succ' ((m : ℝ) + 1), pow_succ' (m : ℝ)]
      linarith
    calc |f (m + 1)|
      _ = |f m + (f (m + 1) - f m)| := by rw [add_sub_cancel]
      _ ≤ |f m| + |f (m + 1) - f m| := abs_add_le _ _
      _ ≤ |f N| + C * (m : ℝ) ^ (d + 1) + C * (m : ℝ) ^ d := add_le_add ih (h m hm)
      _ = |f N| + C * ((m : ℝ) ^ (d + 1) + (m : ℝ) ^ d) := by ring
      _ ≤ |f N| + C * ((m + 1 : ℕ) : ℝ) ^ (d + 1) := by gcongr

/-- A real sequence whose first differences are $O(m^d)$ as $m \to \infty$ is $O(m^{d+1})$. -/
theorem isBigO_pow_succ_of_isBigO_sub {f : ℕ → ℝ} {d : ℕ}
    (h : (fun m ↦ f (m + 1) - f m) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ d) :
    f =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  obtain ⟨C, hC, hbound⟩ := h.exists_nonneg
  obtain ⟨N, hN⟩ := eventually_atTop.1 hbound.bound
  have hN' : ∀ m, N ≤ m → |f (m + 1) - f m| ≤ C * (m : ℝ) ^ d := fun m hm ↦ by
    have hm' := hN m hm
    rwa [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg m) d)] at hm'
  refine IsBigO.of_bound (|f N| + C) (eventually_atTop.2 ⟨max N 1, fun m hm ↦ ?_⟩)
  have hm1 : (1 : ℝ) ≤ (m : ℝ) ^ (d + 1) :=
    one_le_pow₀ (by exact_mod_cast (le_max_right N 1).trans hm)
  rw [Real.norm_eq_abs, Real.norm_of_nonneg (pow_nonneg (Nat.cast_nonneg m) (d + 1)), add_mul]
  exact (abs_le_add_mul_pow_succ_of_abs_sub_le hC hN' m ((le_max_left N 1).trans hm)).trans
    (add_le_add_left (le_mul_of_one_le_right (abs_nonneg _) hm1) _)

/-- A non-negative real sequence with $a(m+1) \leq a(m) + c(m)$, where $c(m) = O(m^d)$ as
$m \to \infty$, is $O(m^{d+1})$. -/
theorem isBigO_pow_succ_of_le_add {a c : ℕ → ℝ} {d : ℕ} (ha : ∀ m, 0 ≤ a m)
    (hc : c =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ d) (h : ∀ m, a (m + 1) ≤ a m + c m) :
    a =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
  let b : ℕ → ℝ := fun m ↦ a 0 + ∑ j ∈ Finset.range m, |c j|
  have hb : b =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (d + 1) := by
    refine isBigO_pow_succ_of_isBigO_sub (hc.abs_left.congr_left fun m ↦ ?_)
    simp only [b, Finset.sum_range_succ]
    ring
  have hab (m : ℕ) : a m ≤ b m := by
    induction m with
    | zero => simp [b]
    | succ m ih =>
      calc a (m + 1)
        _ ≤ a m + c m := h m
        _ ≤ b m + |c m| := add_le_add ih (le_abs_self _)
        _ = b (m + 1) := by simp only [b, Finset.sum_range_succ]; ring
  refine (isBigO_of_le _ fun m ↦ ?_).trans hb
  rw [Real.norm_of_nonneg (ha m), Real.norm_of_nonneg ((ha m).trans (hab m))]
  exact hab m

/-- As $m \to \infty$, $m^d = O(m^{d+1})$. -/
theorem isBigO_natCast_pow_pow_succ (d : ℕ) :
    (fun m : ℕ ↦ (m : ℝ) ^ d) =O[atTop] fun m : ℕ ↦ (m : ℝ) ^ (d + 1) :=
  (isLittleO_pow_pow_atTop_of_lt (Nat.lt_succ_self d)).isBigO.natCast_atTop

/-- A sequence of natural numbers bounded by the sum of two sequences that are $O(g)$ is
$O(g)$. -/
theorem IsBigO.natCast_of_le_add {α : Type*} {l : Filter α} {u v w : α → ℕ} {g : α → ℝ}
    (h : ∀ x, u x ≤ v x + w x) (hv : (fun x ↦ (v x : ℝ)) =O[l] g)
    (hw : (fun x ↦ (w x : ℝ)) =O[l] g) : (fun x ↦ (u x : ℝ)) =O[l] g := by
  refine (isBigO_of_le l fun x ↦ ?_).trans (hv.add hw)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg (by positivity)]
  exact_mod_cast h x

end Asymptotics
