/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic

/-!
# The range of a linear map and the range of its localization

## Main results

* `IsLocalizedModule.exists_smul_mem_range`: an element whose image in the localized module is a
  value of the localized map has a multiple by a denominator which is a value of the map.

## Tags

localized module, range
-/

public section

/-- Let $\Phi \colon N \to P$ be a linear map, $f \colon N \to N'$ and $p \colon P \to P'$
localizations at $S$, and $\Phi' \colon N' \to P'$ linear with $\Phi' \circ f = p \circ \Phi$.  If
the image of $t \in P$ in $P'$ is a value of $\Phi'$, then a multiple of $t$ by an element of $S$ is
a value of $\Phi$. -/
theorem IsLocalizedModule.exists_smul_mem_range {R N P N' P' : Type*} [CommSemiring R]
    [AddCommMonoid N] [AddCommMonoid P] [AddCommMonoid N'] [AddCommMonoid P'] [Module R N]
    [Module R P] [Module R N'] [Module R P'] (S : Submonoid R) (f : N →ₗ[R] N') (p : P →ₗ[R] P')
    [IsLocalizedModule S f] [IsLocalizedModule S p] (Φ : N →ₗ[R] P) (Φ' : N' →ₗ[R] P')
    (hΦ : ∀ x, Φ' (f x) = p (Φ x)) {t : P} {y : N'} (hy : Φ' y = p t) :
    ∃ r ∈ S, r • t ∈ LinearMap.range Φ := by
  obtain ⟨⟨x, b⟩, hx⟩ := IsLocalizedModule.surj S f y
  have h : p (Φ x) = p (b • t) := by
    rw [← hΦ, ← hx, Submonoid.smul_def, map_smul, hy, Submonoid.smul_def, map_smul]
  obtain ⟨c, hc⟩ := (IsLocalizedModule.eq_iff_exists S p).mp h
  refine ⟨c * b, mul_mem c.2 b.2, c • x, ?_⟩
  rw [mul_smul, ← Submonoid.smul_def b, ← Submonoid.smul_def c, ← hc, Submonoid.smul_def,
    Submonoid.smul_def, map_smul]
