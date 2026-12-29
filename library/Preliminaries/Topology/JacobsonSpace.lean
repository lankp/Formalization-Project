/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Topology.Connected.Clopen
public import Mathlib.Topology.JacobsonSpace

/-!
# Locally constant functions on the closed points of a Jacobson space

A function on a connected Jacobson space is constant on the closed points if every closed point has
an open neighborhood on whose closed points the function is constant.

## Main results

* `JacobsonSpace.eq_of_forall_exists_isOpen`: such a function takes the same value at any two closed
  points.

## Tags

Jacobson space, connected space, closed point
-/

public section

open Set Topology

variable {X α : Type*} [TopologicalSpace X]

/-- Let `f` be a function on a preconnected Jacobson space.  If every closed point `x` has an open
neighborhood on whose closed points `f` takes the value `f x`, then `f` takes the same value at any
two closed points. -/
theorem JacobsonSpace.eq_of_forall_exists_isOpen [JacobsonSpace X] [PreconnectedSpace X] {f : X → α}
    (hf : ∀ x ∈ closedPoints X, ∃ V : Set X, IsOpen V ∧ x ∈ V ∧
      ∀ z ∈ V ∩ closedPoints X, f z = f x) {x y : X} (hx : x ∈ closedPoints X)
    (hy : y ∈ closedPoints X) : f x = f y := by
  let W (e : α) : Set X := ⋃₀ {V | IsOpen V ∧ ∀ z ∈ V ∩ closedPoints X, f z = e}
  have hWo (e) : IsOpen (W e) := isOpen_sUnion fun V hV ↦ hV.1
  have hW {e e' : α} (h : (W e ∩ W e').Nonempty) : e = e' := by
    obtain ⟨w, ⟨V, hV, hwV⟩, V', hV', hwV'⟩ := h
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (Z := V ∩ V') ⟨w, hwV, hwV'⟩
      (hV.1.inter hV'.1).isLocallyClosed
    exact (hV.2 z ⟨hz.1, hzc⟩).symm.trans (hV'.2 z ⟨hz.2, hzc⟩)
  have hcov (w : X) : ∃ e, w ∈ W e := by
    obtain ⟨z, hz, hzc⟩ := nonempty_inter_closedPoints (singleton_nonempty w).closure
      isClosed_closure.isLocallyClosed
    obtain ⟨V, hV, hzV, h⟩ := hf z hzc
    exact ⟨f z, V, ⟨hV, h⟩, (specializes_iff_mem_closure.2 hz).mem_open hV hzV⟩
  have hmem {z : X} (hz : z ∈ closedPoints X) : z ∈ W (f z) := by
    obtain ⟨V, hV, hzV, h⟩ := hf z hz
    exact ⟨V, ⟨hV, h⟩, hzV⟩
  have hcl : IsClopen (W (f x)) := by
    refine ⟨⟨?_⟩, hWo _⟩
    have h : (W (f x))ᶜ = ⋃ (e) (_ : e ≠ f x), W e := by
      ext w
      simp only [mem_compl_iff, mem_iUnion, exists_prop]
      refine ⟨fun hw ↦ ?_, fun ⟨e, he, hw⟩ hw' ↦ he (hW ⟨w, hw, hw'⟩)⟩
      obtain ⟨e, he⟩ := hcov w
      exact ⟨e, fun h ↦ hw (h ▸ he), he⟩
    exact h ▸ isOpen_biUnion fun e _ ↦ hWo e
  exact hW ⟨y, hcl.eq_univ ⟨x, hmem hx⟩ ▸ mem_univ y, hmem hy⟩
