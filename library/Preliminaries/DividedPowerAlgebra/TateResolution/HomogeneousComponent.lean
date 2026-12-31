/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/SetVariableDerivation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; the lemmas on homogeneous
components in a module of their own; new proofs.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic

/-!
# Homogeneous components of products and images

The homogeneous components of products, and of images under degree-preserving homomorphisms of
graded algebras. An injective degree-preserving homomorphism reflects degrees.

## References

* [Stacks Project, Tag 0F4I](https://stacks.math.columbia.edu/tag/0F4I)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w

section Product

variable {R : Type u} {C : Type v} [CommRing R] [Ring C] [Algebra R C]
  (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ]

/-- The component of $-x$ of degree $m$ is $-x_m$. -/
theorem gradedPart_neg (x : C) (m : ℕ) : gradedPart Cᵢ (-x) m = -gradedPart Cᵢ x m := by
  have h := gradedPart_add Cᵢ x (-x) m
  rw [add_neg_cancel, gradedPart_zero] at h
  exact eq_neg_of_add_eq_zero_right h.symm

/-- An element is a finite sum of its homogeneous components. -/
theorem exists_gradedPart_decomposition (x : C) :
    ∃ s : Finset ℕ, x = ∑ m ∈ s, gradedPart Cᵢ x m := by
  classical
  exact ⟨(DirectSum.decompose Cᵢ x).support, (DirectSum.sum_support_decompose Cᵢ x).symm⟩

/-- The homogeneous components of a product of two finite sums. -/
theorem gradedPart_mul_sum {s t : Finset ℕ} (a b : ℕ → C) (m : ℕ) :
    gradedPart Cᵢ ((∑ i ∈ s, a i) * ∑ k ∈ t, b k) m =
      ∑ i ∈ s, ∑ k ∈ t, gradedPart Cᵢ (a i * b k) m := by
  rw [Finset.sum_mul_sum, gradedPart_sum]
  exact Finset.sum_congr rfl fun i _ ↦ gradedPart_sum Cᵢ _ _ m

/-- The product of elements of degrees $i$ and $k$ is its component of degree $i + k$. -/
theorem gradedPart_mul_homogeneous {i k m : ℕ} {x y : C} (hx : x ∈ Cᵢ i)
    (hy : y ∈ Cᵢ k) (hm : i + k = m) : gradedPart Cᵢ (x * y) m = x * y :=
  gradedPart_of_mem_same Cᵢ (hm ▸ SetLike.mul_mem_graded hx hy)

/-- The product of elements of degrees $i$ and $k$ has no component of degree $m \ne i + k$. -/
theorem gradedPart_mul_homogeneous_of_ne {i k m : ℕ} {x y : C} (hx : x ∈ Cᵢ i)
    (hy : y ∈ Cᵢ k) (hm : i + k ≠ m) : gradedPart Cᵢ (x * y) m = 0 :=
  gradedPart_of_mem_ne Cᵢ (SetLike.mul_mem_graded hx hy) hm

/-- A subring that contains a homogeneous element contains its components. -/
theorem gradedPart_mem_subring_of_mem_grade {x : C} {i : ℕ} (hx : x ∈ Cᵢ i)
    (P : Subring C) (hxP : x ∈ P) (m : ℕ) : gradedPart Cᵢ x m ∈ P := by
  rcases eq_or_ne i m with rfl | h
  · rwa [gradedPart_of_mem_same Cᵢ hx]
  · rw [gradedPart_of_mem_ne Cᵢ hx h]
    exact P.zero_mem

end Product

section RingHom

variable {R₁ R₂ A₁ A₂ : Type*} [CommRing R₁] [CommRing R₂] [Ring A₁] [Ring A₂] [Algebra R₁ A₁]
  [Algebra R₂ A₂] (𝒜₁ : ℕ → Submodule R₁ A₁) [GradedAlgebra 𝒜₁] (𝒜₂ : ℕ → Submodule R₂ A₂)
  [GradedAlgebra 𝒜₂]

/-- A degree-preserving ring homomorphism, possibly between algebras over different rings, commutes
with homogeneous components. -/
theorem gradedPart_ringHom (φ : A₁ →+* A₂)
    (hφ : ∀ (m : ℕ) (b : A₁), b ∈ 𝒜₁ m → φ b ∈ 𝒜₂ m) (b : A₁) (m : ℕ) :
    gradedPart 𝒜₂ (φ b) m = φ (gradedPart 𝒜₁ b m) := by
  induction b using DirectSum.Decomposition.inductionOn 𝒜₁ with
  | zero => rw [map_zero, gradedPart_zero, gradedPart_zero, map_zero]
  | @homogeneous i b =>
      rcases eq_or_ne i m with rfl | him
      · rw [gradedPart_of_mem_same 𝒜₁ b.2, gradedPart_of_mem_same 𝒜₂ (hφ i b b.2)]
      · rw [gradedPart_of_mem_ne 𝒜₁ b.2 him, gradedPart_of_mem_ne 𝒜₂ (hφ i b b.2) him, map_zero]
  | add b c hb hc => rw [map_add, gradedPart_add, gradedPart_add, hb, hc, map_add]

end RingHom

section Reflect

variable {R : Type u} {A : Type v} {C : Type w} [CommRing R] [Ring A] [Algebra R A]
  [Ring C] [Algebra R C] (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
  (Cᵢ : ℕ → Submodule R C) [GradedAlgebra Cᵢ] (ι : A →ₐ[R] C)
  (hgrade : ∀ (m : ℕ) (a : A), a ∈ Aᵢ m → ι a ∈ Cᵢ m)

include hgrade

/-- A degree-preserving homomorphism commutes with homogeneous components. -/
theorem gradedPart_algHom (a : A) (m : ℕ) :
    gradedPart Cᵢ (ι a) m = ι (gradedPart Aᵢ a m) :=
  gradedPart_ringHom Aᵢ Cᵢ ι.toRingHom hgrade a m

/-- An injective degree-preserving homomorphism reflects degrees. -/
theorem mem_grade_of_map_mem_grade (hinj : Function.Injective ι) (m : ℕ) {a : A}
    (ha : ι a ∈ Cᵢ m) : a ∈ Aᵢ m := by
  have h : a = gradedPart Aᵢ a m :=
    hinj ((gradedPart_of_mem_same Cᵢ ha).symm.trans (gradedPart_algHom Aᵢ Cᵢ ι hgrade a m))
  rw [h]
  exact gradedPart_mem Aᵢ a m

/-- An injective degree-preserving homomorphism reflects the positive even part. -/
theorem mem_positiveEvenPart_of_map_mem_positiveEvenPart
    (hinj : Function.Injective ι) {a : A} (ha : ι a ∈ positiveEvenPart Cᵢ) :
    a ∈ positiveEvenPart Aᵢ := by
  obtain ⟨s, hs⟩ := exists_gradedPart_decomposition Aᵢ a
  rw [hs]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  by_cases hi : ∃ k : ℕ, i = 2 * (k + 1)
  · obtain ⟨k, rfl⟩ := hi
    exact Submodule.mem_iSup_of_mem k (gradedPart_mem Aᵢ a _)
  · rw [hinj ((gradedPart_algHom Aᵢ Cᵢ ι hgrade a i).symm.trans
      ((gradedPart_eq_zero_of_mem_positiveEvenPart Cᵢ ha hi).trans (map_zero ι).symm))]
    exact Submodule.zero_mem _

end Reflect

end DividedPowers.TateResolution
