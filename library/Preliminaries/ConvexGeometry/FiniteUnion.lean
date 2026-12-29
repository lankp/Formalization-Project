/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed
import Mathlib.Data.Fintype.Pigeonhole

/-!
# A cone in a finite union of linear subspaces

A cone over an ordered field that is contained in a finite union of linear subspaces is contained in
one of them.

## Main results

* `PointedCone.exists_forall_mem_of_forall_exists_mem`: this statement.

## Tags

cone, linear subspace, finite union
-/

@[expose] public section

namespace PointedCone

variable {K V : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [AddCommGroup V]
  [Module K V]

/-- If every element of a cone `C` lies in one of finitely many linear subspaces, then `C` is
contained in one of them. -/
theorem exists_forall_mem_of_forall_exists_mem (C : PointedCone K V) {ι : Type*} {t : Finset ι}
    {L : ι → Submodule K V} (h : ∀ v ∈ C, ∃ i ∈ t, v ∈ L i) : ∃ i ∈ t, ∀ v ∈ C, v ∈ L i := by
  classical
  induction t using Finset.induction with
  | empty => simpa using h 0 C.zero_mem
  | insert i t _ ih =>
    by_cases hi : ∀ v ∈ C, v ∈ L i
    · exact ⟨i, Finset.mem_insert_self _ _, hi⟩
    push Not at hi
    obtain ⟨w, hw, hwi⟩ := hi
    suffices h' : ∀ v ∈ C, ∃ j ∈ t, v ∈ L j by
      obtain ⟨j, hj, h''⟩ := ih h'
      exact ⟨j, Finset.mem_insert_of_mem hj, h''⟩
    intro v hv
    obtain ⟨j, hj, hvj⟩ := h v hv
    obtain rfl | hj := Finset.mem_insert.1 hj
    swap
    · exact ⟨j, hj, hvj⟩
    have h1 (n : ℕ) : ∃ k : t, v + ((n : K) + 1) • w ∈ L k := by
      have hn : (0 : K) < n + 1 := by positivity
      obtain ⟨k, hk, hvk⟩ := h _ (C.add_mem hv (smul_mem C hn.le hw))
      obtain rfl | hk := Finset.mem_insert.1 hk
      · exact absurd (((L k).smul_mem_iff hn.ne').1 (((L k).add_mem_iff_right hvj).1 hvk)) hwi
      · exact ⟨⟨k, hk⟩, hvk⟩
    choose k hk using h1
    obtain ⟨n, m, hnm, e⟩ := Finite.exists_ne_map_eq_of_infinite k
    have h2 : w ∈ L (k n) := by
      have h3 := (L (k n)).sub_mem (hk n) (e ▸ hk m)
      rw [add_sub_add_left_eq_sub, ← sub_smul, add_sub_add_right_eq_sub] at h3
      exact ((L (k n)).smul_mem_iff (sub_ne_zero.2 (by exact_mod_cast hnm))).1 h3
    exact ⟨k n, (k n).2, ((L (k n)).add_mem_iff_left ((L (k n)).smul_mem _ h2)).1 (hk n)⟩

end PointedCone
