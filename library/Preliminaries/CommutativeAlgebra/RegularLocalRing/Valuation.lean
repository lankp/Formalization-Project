/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
import Mathlib.Algebra.Module.SpanRankOperations
import Preliminaries.CommutativeAlgebra.RegularLocalRing.PartOfSystemOfParameters
import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParametersUpdate

/-!
# Valuations of regular systems of parameters

Let `S` be a regular local ring and `S ⟶ V` an injective homomorphism to a discrete valuation ring.

## Main results

* `IsLocalRing.exists_addVal_add_sum_le_sum`: the sum of the valuations of a part of a regular
  system of parameters and of units is at most the one of a regular system of parameters.

## Tags

regular local ring, regular system of parameters, discrete valuation ring
-/

public section

open IsDiscreteValuationRing

namespace IsLocalRing

/-- Let $f$ be in the maximal ideal of the regular local ring `S` and $t_1, \dots, t_k \in S$, such
that `f` and the $t_i$ in the maximal ideal are a part of a regular system of parameters.  For an
injective homomorphism from `S` to a discrete valuation ring with valuation `v` there is a regular
system of parameters $x_1, \dots, x_n$ with $v(f) + \sum_i v(t_i) \leq \sum_j v(x_j)$. -/
theorem exists_addVal_add_sum_le_sum {S V : Type*} [CommRing S] [IsRegularLocalRing S] [CommRing V]
    [IsDomain V] [IsDiscreteValuationRing V] {φ : S →+* V} (hφ : Function.Injective φ) {k : ℕ}
    {f : S} (hf : f ∈ maximalIdeal S) {t : Fin k → S}
    (h : ∀ {r : ℕ} (τ : Fin r → Fin k), Function.Injective τ → ∀ z : Fin (r + 1) → maximalIdeal S,
      (z 0).1 = f → (∀ i, (z i.succ).1 = t (τ i)) → IsPartOfRegularSystemOfParameters z)
    {a : ℕ} (ha : addVal V (φ f) = a) {b : Fin k → ℕ} (hb : ∀ i, addVal V (φ (t i)) = b i) :
    ∃ (n : ℕ) (x : Fin n → S) (m : Fin n → ℕ), ringKrullDim S = n ∧
      Ideal.span (Set.range x) = maximalIdeal S ∧ (∀ j, addVal V (φ (x j)) = m j) ∧
        a + ∑ i, b i ≤ ∑ j, m j := by
  classical
  let I := {i // t i ∈ maximalIdeal S}
  let τ := (Fintype.equivFin I).symm
  let z : Fin (Fintype.card I + 1) → maximalIdeal S := Fin.cons ⟨f, hf⟩ fun i ↦ ⟨t (τ i), (τ i).2⟩
  obtain ⟨q, x, hx, hxz⟩ := (h (fun i ↦ (τ i).1) (Subtype.val_injective.comp τ.injective) z rfl
    fun i ↦ rfl).exists_isRegularSystemOfParameters
  have hx0 (j) : φ (x j) ≠ 0 := (map_ne_zero_iff φ hφ).2 fun h0 ↦
    hx.1.ne_zero j (by rw [show x j = 0 from Subtype.ext h0, map_zero])
  choose m hm using fun j ↦ ENat.ne_top_iff_exists.1 (mt addVal_eq_top_iff.1 (hx0 j))
  refine ⟨_, fun j ↦ x j, m, ?_, hx.span_range_eq_maximalIdeal, fun j ↦ (hm j).symm, ?_⟩
  · rw [← IsRegularLocalRing.spanFinrank_maximalIdeal,
      spanFinrank_maximalIdeal_eq_finrank_cotangentSpace, hx.finrank_cotangentSpace]
  have h₀ : m (Fin.castAdd q 0) = a := by
    exact_mod_cast (hm _).trans ((congrArg (fun z ↦ addVal V (φ z.1)) (hxz 0)).trans ha)
  have h₁ (i) : m (Fin.castAdd q i.succ) = b (τ i) := by
    exact_mod_cast (hm _).trans ((congrArg (fun z ↦ addVal V (φ z.1)) (hxz i.succ)).trans (hb _))
  have h₂ : ∑ i, b i = ∑ i, b (τ i) := by
    rw [τ.sum_comp fun i : I ↦ b i]
    have h₃ (i : {i // t i ∉ maximalIdeal S}) : b i = 0 := by
      have h₄ := addVal_eq_zero_iff.2 ((notMem_maximalIdeal.1 i.2).map φ)
      exact_mod_cast (hb i).symm.trans h₄
    rw [← Fintype.sum_subtype_add_sum_subtype (fun i ↦ t i ∈ maximalIdeal S) b,
      Finset.sum_eq_zero fun i _ ↦ h₃ i, add_zero]
  rw [Fin.sum_univ_add, Fin.sum_univ_succ, h₀, h₂]
  simp only [h₁]
  exact Nat.le_add_right _ _

end IsLocalRing
