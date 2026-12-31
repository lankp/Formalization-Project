/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ToricSchemes.Fans.Cone
import Mathlib.Tactic.Linarith

/-!
# Rational cones and saturated submonoids of a lattice

For a lattice `M`, a strongly convex rational cone `σ` of $K ⊗ \mathrm{Hom}(M, ℤ)$ is determined by
the submonoid $σ^∨ ∩ M$ of `M`, and the submonoids that occur are the finitely generated saturated
ones that generate `M`.

## Main results

* `DCAG.Toric.IsRationalCone.eq_of_dualMonoid_eq`: a rational cone `σ` is determined by
  $σ^∨ ∩ M$.
* `DCAG.Toric.existsUnique_isRationalCone_dualMonoid_eq`: a finitely generated saturated
  submonoid that generates `M` is $σ^∨ ∩ M$ for a unique cone `σ`.

## Tags

rational cone, saturated monoid, Gordan
-/

@[expose] public section

open PointedCone
open scoped TensorProduct

namespace DCAG.Toric

variable {K : Type*} [Field K] {M : Type*} [AddCommGroup M]

variable [LinearOrder K] [IsStrictOrderedRing K] [Module.Free ℤ M] [Module.Finite ℤ M]

/-- The lattice point `w` of $\mathrm{Hom}(M, ℤ)$ in $K ⊗ \mathrm{Hom}(M, ℤ)$. -/
local notation "ι" => fun w : Module.Dual ℤ M ↦ (1 : K) ⊗ₜ[ℤ] w

/-- A rational cone consists of the elements on which the elements of $σ^∨ ∩ M$ are
nonnegative. -/
theorem IsRationalCone.mem_iff {σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}
    (hσ : IsRationalCone σ) {v : K ⊗[ℤ] Module.Dual ℤ M} :
    v ∈ σ ↔ ∀ u ∈ dualMonoid σ, 0 ≤ characterPairing K u v := by
  refine ⟨fun hv u hu ↦ hu v hv, fun h ↦ ?_⟩
  obtain ⟨t, rfl⟩ := hσ.exists_hull_eq
  obtain ⟨s, hs⟩ := exists_finset_mem_hull_iff_forall_nonneg' K t
  exact (hs v).2 fun u hu ↦ h u fun x hx ↦ (hs x).1 hx u hu

/-- A strongly convex rational cone `σ` is determined by the submonoid $σ^∨ ∩ M$. -/
theorem IsRationalCone.eq_of_dualMonoid_eq {σ τ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M)}
    (hσ : IsRationalCone σ) (hτ : IsRationalCone τ) (h : dualMonoid σ = dualMonoid τ) : σ = τ :=
  SetLike.ext fun v ↦ by rw [hσ.mem_iff, hτ.mem_iff, h]

omit [Module.Free ℤ M] [Module.Finite ℤ M] in
/-- A point at which the characters of a set are nonnegative is nonnegative on the monoid they
generate. -/
private theorem characterPairing_nonneg_of_mem_closure {s : Set M}
    {v : K ⊗[ℤ] Module.Dual ℤ M} (h : ∀ u ∈ s, 0 ≤ characterPairing K u v) {u : M}
    (hu : u ∈ AddSubmonoid.closure s) : 0 ≤ characterPairing K u v := by
  induction hu using AddSubmonoid.closure_induction with
  | mem u hu => exact h u hu
  | zero => simp
  | add x y _ _ hx hy => simpa using add_nonneg hx hy

variable (K) in
/-- A finitely generated submonoid `S` of a lattice `M` which generates the group `M` and is
saturated, that is, contains `u` when it contains a positive multiple of `u`, is $σ^∨ ∩ M$ for
exactly one strongly convex rational cone `σ`. -/
theorem existsUnique_isRationalCone_dualMonoid_eq {S : AddSubmonoid M} (hfg : AddSubmonoid.FG S)
    (hgen : AddSubgroup.closure (S : Set M) = ⊤)
    (hsat : ∀ (n : ℕ) (u : M), 0 < n → n • u ∈ S → u ∈ S) :
    ∃! σ : PointedCone K (K ⊗[ℤ] Module.Dual ℤ M), IsRationalCone σ ∧ dualMonoid σ = S := by
  classical
  obtain ⟨s, rfl, hs⟩ := (AddSubmonoid.fg_iff S).1 hfg
  lift s to Finset M using hs
  obtain ⟨t, ht⟩ := exists_finset_mem_hull_iff_forall_nonneg K s
  set σ := hull K (ι '' (t : Set (Module.Dual ℤ M))) with hσ
  have hpos {v} (hv : v ∈ σ) {u} (hu : u ∈ AddSubmonoid.closure (s : Set M)) :
      0 ≤ characterPairing K u v :=
    characterPairing_nonneg_of_mem_closure ((ht v).1 hv) hu
  have h1 : IsRationalCone σ := by
    refine ⟨⟨t, rfl⟩, fun v hv hv0 hv' ↦ hv0 (ext_characterPairing fun u ↦ ?_)⟩
    rw [map_zero]
    have hu : u ∈ AddSubgroup.closure (AddSubmonoid.closure (s : Set M) : Set M) :=
      hgen ▸ AddSubgroup.mem_top u
    induction hu using AddSubgroup.closure_induction with
    | mem u hu =>
      have := hpos hv' hu
      rw [map_neg] at this
      exact le_antisymm (by linarith) (hpos hv hu)
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | neg x _ hx => simp [hx]
  have h2 : dualMonoid σ = AddSubmonoid.closure (s : Set M) := by
    refine le_antisymm (fun u hu ↦ ?_) fun u hu v hv ↦ hpos hv hu
    obtain ⟨t', ht'⟩ := AddSubmonoid.exists_finset_dual_forall_nonneg_iff s
    obtain ⟨n, hn, h⟩ := (ht' u).1 fun w hw ↦ by
      have : (1 : K) ⊗ₜ[ℤ] w ∈ σ := (ht _).2 fun x hx ↦ by
        simpa using (ht' x).2 ⟨1, one_pos, by simpa using AddSubmonoid.subset_closure hx⟩ w hw
      simpa using hu _ this
    exact hsat n u hn h
  exact ⟨σ, ⟨h1, h2⟩, fun τ hτ ↦ hτ.1.eq_of_dualMonoid_eq h1 (hτ.2.trans h2.symm)⟩

end DCAG.Toric
