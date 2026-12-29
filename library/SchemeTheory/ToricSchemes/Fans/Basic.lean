/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Fans.Defs

/-!
# The pairing, the monoids and the half-spaces

Elementary properties of the notions of `library/SchemeTheory/ToricSchemes/Fans/Defs.lean`: the
pairing of the lattice
`M` with $K ⊗ \mathrm{Hom}(M, ℤ)$, the monoid $S_σ$ of a cone, the half-spaces of an element of `M`,
and the set of cones $Δ_u$.

## References

* [Lan26m] P. Lank, Reminder B.1.

## Tags

rational cone, fan, half-space
-/

@[expose] public section

open scoped TensorProduct

namespace DCAG.Toric

variable (K : Type*) [Field K] {M : Type*} [AddCommGroup M]

@[simp]
theorem characterPairing_tmul (m : M) (a : K) (w : Module.Dual ℤ M) :
    characterPairing K m (a ⊗ₜ w) = w m • a := by
  simp [characterPairing]

variable {K} [LinearOrder K] [IsStrictOrderedRing K]

@[simp]
theorem mem_dualMonoid {σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} {m : M} :
    m ∈ dualMonoid σ ↔ ∀ v ∈ σ, 0 ≤ characterPairing K m v :=
  .rfl

theorem dualMonoid_anti {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} (h : τ ≤ σ) :
    dualMonoid σ ≤ dualMonoid τ := fun _ hm v hv ↦ hm v (h hv)

variable {u : M} {v : K ⊗[ℤ] Module.Dual ℤ M}

theorem mem_signedHalfSpace {s : SignType} : v ∈ signedHalfSpace u s ↔
    (s ≠ -1 → 0 ≤ characterPairing K u v) ∧ (s ≠ 1 → characterPairing K u v ≤ 0) :=
  .rfl

@[simp]
theorem mem_signedHalfSpace_one : v ∈ signedHalfSpace u 1 ↔ 0 ≤ characterPairing K u v := by
  simp [signedHalfSpace, ← SetLike.mem_coe]

@[simp]
theorem mem_signedHalfSpace_neg_one :
    v ∈ signedHalfSpace u (-1) ↔ characterPairing K u v ≤ 0 := by
  simp [signedHalfSpace, ← SetLike.mem_coe]

@[simp]
theorem mem_signedHalfSpace_zero : v ∈ signedHalfSpace u 0 ↔ characterPairing K u v = 0 := by
  rw [le_antisymm_iff, and_comm]
  simp [signedHalfSpace, ← SetLike.mem_coe]

theorem mem_cutFan {Δ : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))}
    {τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)} :
    τ ∈ cutFan Δ u ↔ ∃ σ ∈ Δ, ∃ s : SignType, σ ⊓ signedHalfSpace u s = τ :=
  .rfl

end DCAG.Toric
