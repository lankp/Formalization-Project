/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/GradedAlgebra/AssociatedPrimesHomogeneous.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.GradedAlgebra.FinitelyGenerated

/-!
# Associated primes of a homogeneous ideal

Let `A` be an `ℕ`-graded ring and `I` a homogeneous ideal. Every prime of the form `(I : x)` is
homogeneous. Over a Noetherian ring, every associated prime of `I` is homogeneous.

## Main results

* `DCAG.GradedRing.proj_mul_left_eq`: if `y` is homogeneous of degree `j`, then the component of
  `y * x` of degree `j + m` is `y` times the component of `x` of degree `m`.
* `DCAG.GradedRing.mul_mem_isHomogeneous_iff_forall_proj`: for `y` homogeneous, `y * x ∈ I` if and
  only if the product of `y` with every homogeneous component of `x` lies in `I`.

## Implementation notes

Among the `x` with `p = (I : x)` whose nonzero components all lie outside `I`, choose one with the
fewest nonzero components. Then `b * x_m ∉ I` for `b ∉ p` homogeneous and `x_m ≠ 0`. Hence the top
component of every element of `p` lies in `p`.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
* [Stacks Project, Tag 0BXL](https://stacks.math.columbia.edu/tag/0BXL)
-/

@[expose] public section

open DirectSum SetLike GradedRing

namespace DCAG.GradedRing

variable {σ A : Type*} [CommRing A] [SetLike σ A] [AddSubmonoidClass σ A]

variable (𝒜 : ℕ → σ) [_root_.GradedRing 𝒜]

/-- The degree-`j + m` component of `y * x` is `y` times the degree-`m` component of `x`. -/
theorem proj_mul_left_eq {y : A} {j : ℕ} (hy : y ∈ 𝒜 j) (x : A) (m : ℕ) :
    proj 𝒜 (j + m) (y * x) = y * proj 𝒜 m x := by
  rw [mul_comm y x, _root_.proj_mul_eq 𝒜 x y j (j + m) hy (Nat.le_add_right j m),
    show j + m - j = m from by lia, mul_comm]

/-- A product with a homogeneous element lies in a homogeneous ideal exactly when all the degreewise
products do. -/
theorem mul_mem_isHomogeneous_iff_forall_proj {I : Ideal A} (hI : Ideal.IsHomogeneous 𝒜 I)
    {y : A} {j : ℕ} (hy : y ∈ 𝒜 j) (x : A) :
    y * x ∈ I ↔ ∀ m : ℕ, y * proj 𝒜 m x ∈ I := by
  classical
  refine ⟨fun h m ↦ ?_, fun h ↦ ?_⟩
  · have hmem := hI (j + m) h
    rw [← GradedRing.proj_apply, proj_mul_left_eq 𝒜 hy x m] at hmem
    exact hmem
  · have hmul : y * x = ∑ m ∈ (decompose 𝒜 x).support, y * (decompose 𝒜 x m : A) := by
      rw [← Finset.mul_sum, DirectSum.sum_support_decompose 𝒜 x]
    rw [hmul]
    refine Ideal.sum_mem _ fun m _ ↦ ?_
    rw [← GradedRing.proj_apply]
    exact h m

end DCAG.GradedRing
