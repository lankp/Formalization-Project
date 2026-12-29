/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Order.Ring.Nat

/-!
# Sequences of polynomial growth: the definition

## Main definitions

* `HasPolynomialGrowth`: a sequence $(a_n)_{n \geq 0}$ of natural numbers has polynomial growth if
  $a_n \leq c (n+1)^d$ for all $n$, for some natural constants $c$ and $d$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §2.4.

## Tags

polynomial growth
-/

@[expose] public section

/-- A sequence `a : ℕ → ℕ` has polynomial growth if there are constants `c` and `d` with
$a_n \leq c (n+1)^d$ for all $n$ ([Lan26l, §2.4]). -/
def HasPolynomialGrowth (a : ℕ → ℕ) : Prop :=
  ∃ c d : ℕ, ∀ n, a n ≤ c * (n + 1) ^ d
