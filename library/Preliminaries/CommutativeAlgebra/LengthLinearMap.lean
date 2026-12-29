/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
public import Mathlib.RingTheory.Length

/-!
# Length of the module of linear maps from a finite free module

For a finite free module $F$ over a commutative ring $R$ and an $R$-module $M$, the
length of $\operatorname{Hom}_R(F, M)$ is $\operatorname{rank}(F)$ times the length of $M$.

## Main results

* `Module.length_linearMap_of_free`: the formula.

## Tags

length, free module
-/

public section

/-- The length of $\operatorname{Hom}_R(F, M)$, for `F` finite free, is the rank of `F` times the
length of `M`. -/
theorem Module.length_linearMap_of_free {R : Type*} [CommRing R] (F M : Type*)
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F] [AddCommGroup M]
    [Module R M] :
    Module.length R (F →ₗ[R] M) = Module.finrank R F * Module.length R M := by
  rcases subsingleton_or_nontrivial R with _ | _
  · have := Module.subsingleton R M
    simp [Module.length_eq_zero]
  let b := Module.Free.chooseBasis R F
  rw [← (b.constr R).length_eq, Module.length_pi, Module.finrank_eq_nat_card_basis b,
    ENat.card_eq_coe_natCard]
