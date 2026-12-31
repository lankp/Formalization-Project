/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/LiftPresentation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.DirectSum.Decomposition

/-!
# Lifting a presentation of a graded algebra along a nilpotent ideal

Let `ε : A → k` be an augmented `k`-algebra, `I ⊆ ker ε` an ideal, `Q` a graded `A`-algebra and
`Q → P` a map of graded rings over `ε` that identifies `P` with `Q/IQ`. Let `k[X] → P`, `X_i ↦ x_i`,
be a surjection with `x_i` homogeneous of degree `d_i`.  The file proves:

* the `x_i` lift to homogeneous elements `q_i ∈ Q` of degree `d_i`;
* if `I` is nilpotent, then `A[X] → Q`, `X_i ↦ q_i`, is surjective;
* if `I² = 0`, then every homogeneous relation of `P` lifts to a homogeneous relation of `Q`;
* if moreover `Q` is flat over `A`, then the lifted relations generate all relations of `Q`;
* if moreover `I = ker ε`, then `I • Q_e ≃ I ⊗[k] P_e`.

## Main results

* `DirectSum.coe_decompose_map`: an additive map that preserves degrees commutes with the
  decompositions.
-/

@[expose] public section

open DirectSum

namespace DirectSum

section Decompose

variable {ι : Type*} [DecidableEq ι] {M N σM σN : Type*}
  [AddCommMonoid M] [AddCommMonoid N] [SetLike σM M] [AddSubmonoidClass σM M]
  [SetLike σN N] [AddSubmonoidClass σN N] {ℳ : ι → σM} {𝒩 : ι → σN}
  [Decomposition ℳ] [Decomposition 𝒩]

/-- An additive map between graded additive monoids which preserves degrees commutes with the
graded decomposition: the degree-`i` component of `f z` is the image of the degree-`i`
component of `z`. The two gradings may be indexed by submodules over different base rings. -/
theorem coe_decompose_map (f : M →+ N) (hmem : ∀ (i : ι) (x : M), x ∈ ℳ i → f x ∈ 𝒩 i)
    (i : ι) (z : M) :
    ((decompose 𝒩 (f z)) i : N) = f ((decompose ℳ z) i : M) := by
  refine Decomposition.inductionOn ℳ (by simp) (fun {j} m ↦ ?_) (fun m m' ih ih' ↦ ?_) z
  · rcases eq_or_ne j i with rfl | h
    · rw [decompose_of_mem_same ℳ m.2, decompose_of_mem_same 𝒩 (hmem j m m.2)]
    · rw [decompose_of_mem_ne ℳ m.2 h, decompose_of_mem_ne 𝒩 (hmem j m m.2) h, map_zero]
  · simp [ih, ih']

end Decompose

end DirectSum
