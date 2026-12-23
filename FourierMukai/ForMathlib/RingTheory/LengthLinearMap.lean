/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.RingTheory.Length

/-!
# Length of the module of linear maps from a finite free module

For a finite free module $F$ over a nontrivial commutative ring $R$ and an $R$-module $M$, the
length of $\operatorname{Hom}_R(F, M)$ is $\operatorname{rank}(F)$ times the length of $M$.

## Main results

* `Module.length_linearMap_of_free`: the formula.

## Tags

length, free module
-/

/-- The length of $\operatorname{Hom}_R(F, M)$, for `F` finite free, is the rank of `F` times the
length of `M`. -/
theorem Module.length_linearMap_of_free {R : Type*} [CommRing R] [Nontrivial R] (F M : Type*)
    [AddCommGroup F] [Module R F] [Module.Free R F] [Module.Finite R F] [AddCommGroup M]
    [Module R M] :
    Module.length R (F →ₗ[R] M) = Module.finrank R F * Module.length R M := by
  let b := Module.Free.chooseBasis R F
  rw [← (b.constr R).length_eq, Module.length_pi, Module.finrank_eq_nat_card_basis b,
    ENat.card_eq_coe_natCard]
