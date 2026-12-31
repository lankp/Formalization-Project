/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Localization/ColonIdeal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Localization.Ideal

/-!
# Colon ideals and localization

## Main results

* `Ideal.map_colon_of_fg`: `(I : J) S = (I S : J S)` for a localization `S` of `R` and a finitely
  generated ideal `J`.
-/

@[expose] public section

universe u v

namespace Ideal

/-- Let `J` be finitely generated. If each element of `x J` has a multiple by an element of `M` that
lies in `I`, then so has `x J` itself. -/
private theorem exists_mul_mem_colon {R : Type u} [CommRing R] (M : Submonoid R) {I J : Ideal R}
    (hJ : J.FG) {x : R} (h : ∀ y ∈ J, ∃ m ∈ M, m * (x * y) ∈ I) :
    ∃ m ∈ M, m * x ∈ I.colon (J : Set R) := by
  obtain ⟨t, rfl⟩ := hJ
  choose! m hm hI using fun y (hy : y ∈ t) ↦ h y (subset_span hy)
  refine ⟨∏ y ∈ t, m y, _root_.prod_mem hm, ?_⟩
  rw [Submodule.colon_span]
  refine Submodule.mem_colon.mpr fun y hy ↦ ?_
  obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem m (Finset.mem_coe.mp hy)
  rw [smul_eq_mul, hc, show m y * c * x * y = c * (m y * (x * y)) by ring]
  exact I.mul_mem_left c (hI y hy)

/-- Let `S` be a localization of `R`, and `I`, `J` ideals of `R` with `J` finitely generated. Then
`(I : J) S = (I S : J S)`. -/
theorem map_colon_of_fg {R : Type u} [CommRing R] (M : Submonoid R)
    (S : Type v) [CommRing S] [Algebra R S] [IsLocalization M S]
    (I J : Ideal R) (hJ : (J : Submodule R R).FG) :
    (I.colon (J : Set R)).map (algebraMap R S) =
      (I.map (algebraMap R S)).colon ((J.map (algebraMap R S) : Ideal S) : Set S) := by
  refine le_antisymm (map_le_iff_le_comap.mpr fun r hr ↦ ?_) fun z hz ↦ ?_
  · rw [mem_comap, show map (algebraMap R S) J = span (algebraMap R S '' J) from rfl,
      Submodule.colon_span, Submodule.mem_colon]
    rintro _ ⟨y, hy, rfl⟩
    rw [smul_eq_mul, ← map_mul]
    exact mem_map_of_mem _ (Submodule.mem_colon.mp hr y hy)
  · obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq M z
    refine (IsLocalization.mk'_mem_map_algebraMap_iff M S _ x s).mpr
      (exists_mul_mem_colon M hJ fun y hy ↦ ?_)
    have h := Submodule.mem_colon.mp hz _ (mem_map_of_mem (algebraMap R S) hy)
    rw [smul_eq_mul, ← IsLocalization.mk'_one (M := M) S y, ← IsLocalization.mk'_mul, mul_one] at h
    exact (IsLocalization.mk'_mem_map_algebraMap_iff M S I _ s).mp h

end Ideal
