/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.TorusForm.Character.Defs

/-!
# The characters of a torus are multiplicative
-/

@[expose] public section

open Module AddMonoidAlgebra

universe u

namespace DCAG.Toric

variable (k K : Type u) [Field k] [Field K] {M : Type u} [AddCommGroup M] [Algebra k[M] K]

/-- The character $χ^u$ is the image of the basis element `u` of $k[M]$. -/
theorem coe_character (u : M) : (character k K u : K) = algebraMap k[M] K (single u 1) := rfl

/-- $χ^{u + v} = χ^u χ^v$. -/
theorem character_add (u v : M) : character k K (u + v) = character k K u * character k K v := by
  simp [character]

@[simp] theorem character_zero : character k K (0 : M) = 1 := by simp [character]

/-- $χ^{-u} = (χ^u)^{-1}$. -/
theorem character_neg (u : M) : character k K (-u) = (character k K u)⁻¹ := by simp [character]

/-- The character of a sum is the product of the characters. -/
theorem character_sum {ι : Type*} (s : Finset ι) (f : ι → M) :
    character k K (∑ i ∈ s, f i) = ∏ i ∈ s, character k K (f i) := by
  simp [character, ofAdd_sum]

end DCAG.Toric
