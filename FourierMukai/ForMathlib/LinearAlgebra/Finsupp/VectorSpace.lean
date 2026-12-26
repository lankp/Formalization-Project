/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.LinearAlgebra.Finsupp.VectorSpace

/-!
# The basis of a direct sum of modules

## Main results

* `DFinsupp.basis_apply`: the vectors of the basis of a direct sum which bases of the summands
  define.

## Tags

basis, direct sum
-/

public section

namespace DFinsupp

variable {ι R : Type*} {M : ι → Type*} [Semiring R] [∀ i, AddCommMonoid (M i)]
  [∀ i, Module R (M i)] [DecidableEq ι]

/-- The vectors of the basis of a direct sum are the basis vectors of the summands. -/
@[simp]
theorem basis_apply {η : ι → Type*} (b : ∀ i, Module.Basis (η i) R (M i)) (x : Σ i, η i) :
    DFinsupp.basis b x = single x.1 (b x.1 x.2) := by
  refine (DFinsupp.basis b).repr.injective ?_
  rw [Module.Basis.repr_self]
  change _ = (sigmaFinsuppLequivDFinsupp R).symm
    (mapRange.linearEquiv (fun i ↦ (b i).repr) (single x.1 (b x.1 x.2)))
  rw [LinearEquiv.eq_symm_apply]
  refine (sigmaFinsuppEquivDFinsupp_single x (1 : R)).trans ?_
  rw [mapRange.linearEquiv_apply, mapRange_single, Module.Basis.repr_self]

end DFinsupp
