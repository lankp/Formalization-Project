/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/Veronese.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# The Veronese grading

For a graded ring `⨁ₙ 𝒜 n` and a number `d`, the groups `𝒜 (n * d)` form a graded monoid.
-/

@[expose] public section

namespace DCAG.Veronese

variable {A : Type*} [CommRing A] {σ : Type*} [SetLike σ A] [AddSubgroupClass σ A]
variable (𝒜 : ℕ → σ) [GradedRing 𝒜]

/-- The family `n ↦ S_{nd}` contains `1` in degree `0` and is compatible with multiplication. -/
@[ega "II 2.1.1" "partial"]
instance veroneseGradedMonoid (d : ℕ) :
    SetLike.GradedMonoid (fun n ↦ 𝒜 (n * d)) where
  one_mem := by simpa using SetLike.GradedOne.one_mem (A := 𝒜)
  mul_mem := by
    intro i j gi gj hi hj
    rw [add_mul]
    exact SetLike.GradedMul.mul_mem hi hj

end DCAG.Veronese
