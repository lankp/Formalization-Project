/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.RingTheory.DividedPowers.TateResolution.SetVariableDerivation

/-!
# Subrings given by conditions on the homogeneous components

Let $A = \bigoplus_m A_m$ be a graded algebra and $L_0, L_1, \dots$ submodules of $A$ with
$1 \in L_0$ and $(L_i \cap A_i)(L_j \cap A_j) \subseteq L_{i+j}$.  The elements of $A$ whose
component of degree $m$ lies in $L_m$ for every $m$ form a subring.  A property of the components
of all elements of an algebra is thereby reduced to its homogeneous generators.

## Main definitions

* `DividedPowers.TateResolution.componentSubring`: this subring.

## Tags

graded algebra, homogeneous component, subring
-/

@[expose] public section

namespace DividedPowers.TateResolution

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A] (𝒜 : ℕ → Submodule R A)
  [GradedAlgebra 𝒜] (L : ℕ → Submodule R A)

/-- For submodules $L_m$ with $1 \in L_0$ and $(L_i \cap A_i)(L_j \cap A_j) \subseteq L_{i+j}$, the
subring of the elements of $A$ whose component of degree $m$ lies in $L_m$ for every $m$. -/
def componentSubring (hone : (1 : A) ∈ L 0)
    (hmul : ∀ i j : ℕ, ∀ x ∈ 𝒜 i, ∀ y ∈ 𝒜 j, x ∈ L i → y ∈ L j → x * y ∈ L (i + j)) :
    Subring A where
  carrier := {x | ∀ m : ℕ, gradedPart 𝒜 x m ∈ L m}
  zero_mem' m := by rw [gradedPart_zero]; exact zero_mem _
  one_mem' m := by
    rcases eq_or_ne 0 m with rfl | hm
    · rwa [gradedPart_of_mem_same _ (SetLike.one_mem_graded 𝒜)]
    · rw [gradedPart_of_mem_ne _ (SetLike.one_mem_graded 𝒜) hm]; exact zero_mem _
  add_mem' hx hy m := by rw [gradedPart_add]; exact add_mem (hx m) (hy m)
  neg_mem' hx m := by rw [gradedPart_neg]; exact neg_mem (hx m)
  mul_mem' {x y} hx hy m := by
    obtain ⟨s, hs⟩ := exists_gradedPart_decomposition 𝒜 x
    obtain ⟨t, ht⟩ := exists_gradedPart_decomposition 𝒜 y
    have hxy : gradedPart 𝒜 (x * y) m =
        ∑ i ∈ s, ∑ k ∈ t, gradedPart 𝒜 (gradedPart 𝒜 x i * gradedPart 𝒜 y k) m := by
      conv_lhs => rw [hs, ht]
      exact gradedPart_mul_sum 𝒜 _ _ m
    rw [hxy]
    refine sum_mem fun i _ ↦ sum_mem fun k _ ↦ ?_
    by_cases hik : i + k = m
    · rw [gradedPart_mul_homogeneous _ (gradedPart_mem _ x i) (gradedPart_mem _ y k) hik, ← hik]
      exact hmul i k _ (gradedPart_mem _ x i) _ (gradedPart_mem _ y k) (hx i) (hy k)
    · rw [gradedPart_mul_homogeneous_of_ne _ (gradedPart_mem _ x i) (gradedPart_mem _ y k) hik]
      exact zero_mem _

variable {𝒜 L}

/-- An element lies in `componentSubring` if and only if its component of degree `m` lies in
`L m` for every `m`. -/
theorem mem_componentSubring_iff {hone : (1 : A) ∈ L 0}
    {hmul : ∀ i j : ℕ, ∀ x ∈ 𝒜 i, ∀ y ∈ 𝒜 j, x ∈ L i → y ∈ L j → x * y ∈ L (i + j)} {x : A} :
    x ∈ componentSubring 𝒜 L hone hmul ↔ ∀ m : ℕ, gradedPart 𝒜 x m ∈ L m :=
  Iff.rfl

/-- A homogeneous element of degree `k` lying in `L k` lies in `componentSubring`. -/
theorem mem_componentSubring_of_mem_grade {hone : (1 : A) ∈ L 0}
    {hmul : ∀ i j : ℕ, ∀ x ∈ 𝒜 i, ∀ y ∈ 𝒜 j, x ∈ L i → y ∈ L j → x * y ∈ L (i + j)} {k : ℕ}
    {x : A} (hx : x ∈ 𝒜 k) (h : x ∈ L k) : x ∈ componentSubring 𝒜 L hone hmul := by
  refine mem_componentSubring_iff.2 fun m ↦ ?_
  rcases eq_or_ne k m with rfl | hm
  · rwa [gradedPart_of_mem_same _ hx]
  · rw [gradedPart_of_mem_ne _ hx hm]
    exact zero_mem _

end DividedPowers.TateResolution
