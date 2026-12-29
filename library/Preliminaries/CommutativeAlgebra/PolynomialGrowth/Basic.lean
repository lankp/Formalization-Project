/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Ring.Nat
public import Preliminaries.CommutativeAlgebra.PolynomialGrowth.Defs

/-!
# Sequences of polynomial growth

A sequence $(a_n)_{n \geq 0}$ of natural numbers has polynomial growth if $a_n \leq c (n+1)^d$
for all $n$, for some constants $c$ and $d$: `HasPolynomialGrowth`.

## Main results

* `HasPolynomialGrowth.of_forall_ge`: a bound for large `n` suffices.
* `HasPolynomialGrowth.add`, `HasPolynomialGrowth.mono`: sums and smaller sequences.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.4.

## Tags

polynomial growth
-/

public section

/-- `a` has polynomial growth if and only if $a_n \leq c (n+1)^d$ for all $n$, for some constants
`c` and `d`. -/
theorem hasPolynomialGrowth_iff {a : ℕ → ℕ} :
    HasPolynomialGrowth a ↔ ∃ c d : ℕ, ∀ n, a n ≤ c * (n + 1) ^ d :=
  Iff.rfl

namespace HasPolynomialGrowth

variable {a b : ℕ → ℕ}

/-- A sequence bounded by a sequence of polynomial growth has polynomial growth. -/
theorem mono (hb : HasPolynomialGrowth b) (h : ∀ n, a n ≤ b n) : HasPolynomialGrowth a := by
  obtain ⟨c, d, hcd⟩ := hb
  exact ⟨c, d, fun n ↦ (h n).trans (hcd n)⟩

/-- The sum of two sequences of polynomial growth has polynomial growth. -/
theorem add (ha : HasPolynomialGrowth a) (hb : HasPolynomialGrowth b) :
    HasPolynomialGrowth fun n ↦ a n + b n := by
  obtain ⟨c, d, hcd⟩ := ha
  obtain ⟨c', d', hcd'⟩ := hb
  refine ⟨c + c', max d d', fun n ↦ ?_⟩
  rw [add_mul]
  exact Nat.add_le_add
    ((hcd n).trans (Nat.mul_le_mul_left c (Nat.pow_le_pow_right n.succ_pos (le_max_left d d'))))
    ((hcd' n).trans (Nat.mul_le_mul_left c' (Nat.pow_le_pow_right n.succ_pos (le_max_right d d'))))

/-- A bound $a_n \leq c (n+1)^d$ for all $n \geq N$ gives polynomial growth. -/
theorem of_forall_ge {c d : ℕ} (N : ℕ) (h : ∀ n, N ≤ n → a n ≤ c * (n + 1) ^ d) :
    HasPolynomialGrowth a := by
  refine ⟨c + ∑ i ∈ Finset.range N, a i, d, fun n ↦ ?_⟩
  have hpow : 1 ≤ (n + 1) ^ d := Nat.one_le_pow _ _ n.succ_pos
  rcases le_or_gt N n with hn | hn
  · exact (h n hn).trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  · calc a n
      _ ≤ ∑ i ∈ Finset.range N, a i :=
        Finset.single_le_sum (f := a) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 hn)
      _ ≤ c + ∑ i ∈ Finset.range N, a i := Nat.le_add_left _ _
      _ ≤ (c + ∑ i ∈ Finset.range N, a i) * (n + 1) ^ d := Nat.le_mul_of_pos_right _ hpow

/-- A constant multiple of a sequence of polynomial growth has polynomial growth. -/
theorem const_mul (ha : HasPolynomialGrowth a) (m : ℕ) :
    HasPolynomialGrowth fun n ↦ m * a n := by
  obtain ⟨c, d, h⟩ := ha
  exact ⟨m * c, d, fun n ↦ (Nat.mul_le_mul_left m (h n)).trans (mul_assoc m c _).ge⟩

end HasPolynomialGrowth

/-- A constant sequence has polynomial growth. -/
theorem hasPolynomialGrowth_const (c : ℕ) : HasPolynomialGrowth fun _ ↦ c :=
  ⟨c, 0, fun _ ↦ by simp⟩

/-- A nonzero constant multiple of a sequence has polynomial growth if and only if the sequence
has. -/
theorem hasPolynomialGrowth_const_mul_iff {a : ℕ → ℕ} {m : ℕ} (hm : m ≠ 0) :
    HasPolynomialGrowth (fun n ↦ m * a n) ↔ HasPolynomialGrowth a :=
  ⟨fun h ↦ h.mono fun _ ↦ Nat.le_mul_of_pos_left _ (Nat.pos_of_ne_zero hm), fun h ↦ h.const_mul m⟩
