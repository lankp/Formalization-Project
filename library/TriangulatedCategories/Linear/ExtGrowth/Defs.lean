/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Linear.Basic
public import Mathlib.CategoryTheory.Shift.Basic
public import Mathlib.LinearAlgebra.Dimension.Basic

/-!
# Polynomial growth of the groups $\operatorname{Hom}(E, F[n])$: the definition

## Main definitions

* `CategoryTheory.HasPolynomialExtGrowth`: a pair `(E, F)` of objects of a `k`-linear category with
  a shift has polynomial growth of extensions if the dimensions of the `k`-modules
  $\operatorname{Hom}(E, F[n])$, $n \geq 0$, are bounded by $c (n+1)^d$ for some constants $c$ and
  $d$.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, §1.3 and §6.

## Tags

polynomial growth, Ext, linear category, shift
-/

@[expose] public section

universe w v u

namespace CategoryTheory

variable (k : Type w) {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ] [Semiring k]
  [Linear k C]

/-- The pair `(E, F)` of objects of a `k`-linear category with a shift has polynomial growth of
extensions if $\dim_k \operatorname{Hom}(E, F[n]) \leq c (n+1)^d$ for all $n \geq 0$, for some
constants $c$ and $d$.  In particular these `k`-modules have finite rank. -/
def HasPolynomialExtGrowth (E F : C) : Prop :=
  ∃ c d : ℕ, ∀ n : ℕ, Module.rank k (E ⟶ F⟦(n : ℤ)⟧) ≤ ((c * (n + 1) ^ d : ℕ) : Cardinal.{v})

end CategoryTheory
