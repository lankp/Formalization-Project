/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.LinearAlgebra.Basis.Basic

/-!
# A basis of the kernel of a linear form

Let `F` be a free module with basis `b₀, …, bₙ` and `φ` a linear map from `F` to a module generated
freely by `σ`, with `φ(b_l) = t_l σ` and `t_i = 1`. The elements `b_l - t_l b_i` for `l ≠ i` form a
basis of the kernel of `φ`.

## Main results

* `Module.Basis.exists_basis_of_map_eq_sub`: the statement above, for a module mapping injectively
  into the kernel.
-/

public section

namespace Module.Basis

variable {R F N L : Type*} [CommRing R] [AddCommGroup F] [Module R F] [AddCommGroup N] [Module R N]
  [AddCommGroup L] [Module R L] {n : ℕ}

/-- Let `F` have the basis `b₀, …, bₙ` and let `φ : F → L` be linear with `φ(b_l) = t_l σ`, where
`t_i = 1` and `σ` has no annihilator. Let `ι : N → F` be injective with `φ ∘ ι = 0`. Elements `m_j`
of `N` with `ι(m_j) = b_l - t_l b_i`, where `l` runs through the indices other than `i`, form a
basis of `N`. -/
theorem exists_basis_of_map_eq_sub (b : Basis (Fin (n + 1)) R F) (φ : F →ₗ[R] L) (ι : N →ₗ[R] F)
    (hι : Function.Injective ι) (hφι : φ ∘ₗ ι = 0) {σ : L} (hσ : ∀ r : R, r • σ = 0 → r = 0)
    {t : Fin (n + 1) → R} {i : Fin (n + 1)} (ht : t i = 1) (hφ : ∀ l, φ (b l) = t l • σ)
    (m : Fin n → N) (hm : ∀ j, ι (m j) = b (i.succAbove j) - t (i.succAbove j) • b i) :
    ∃ b' : Basis (Fin n) R N, ∀ j, b' j = m j := by
  have hsum (c : Fin n → R) : ι (∑ j, c j • m j) = ∑ j, c j • b (i.succAbove j) -
      (∑ j, c j * t (i.succAbove j)) • b i := by
    simp only [map_sum, map_smul, hm, smul_sub, Finset.sum_sub_distrib, Finset.sum_smul, smul_smul]
  have hrepr (c : Fin n → R) (r : R) (j : Fin n) :
      b.repr (∑ k, c k • b (i.succAbove k) - r • b i) (i.succAbove j) = c j := by
    simp [Finsupp.single_apply, Fin.succAbove_ne]
  refine ⟨Basis.mk (v := m) (Fintype.linearIndependent_iff.2 fun c hc j ↦ ?_) fun x _ ↦ ?_,
    fun j ↦ by simp⟩
  · have h := hsum c
    rw [hc, map_zero] at h
    simpa [← h] using (hrepr c (∑ j, c j * t (i.succAbove j)) j).symm
  · have hx : ι x = ∑ l, b.repr (ι x) l • b l := (b.sum_repr _).symm
    have h0 : ∑ l, b.repr (ι x) l * t l = 0 := by
      refine hσ _ ?_
      have : φ (∑ l, b.repr (ι x) l • b l) = 0 := by
        rw [b.sum_repr]
        exact LinearMap.congr_fun hφι x
      simpa only [map_sum, map_smul, hφ, Finset.sum_smul, smul_smul] using this
    rw [Fin.sum_univ_succAbove _ i, ht, mul_one] at h0
    have : x = ∑ j, b.repr (ι x) (i.succAbove j) • m j := by
      refine hι ?_
      rw [hsum]
      conv_lhs => rw [hx, Fin.sum_univ_succAbove _ i, eq_neg_of_add_eq_zero_left h0]
      rw [neg_smul, neg_add_eq_sub]
    rw [this]
    exact Submodule.sum_mem _ fun j _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

end Module.Basis
