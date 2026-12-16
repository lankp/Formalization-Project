/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Spectrum.Prime.Basic
import StacksFrontier.Algebra.Module.IPowerTorsion

/-!
# `I`-power torsion for a finitely generated ideal, elementwise

AxiomMath's `IsIPowerTorsion R M I` (Stacks 05E6) asks that every element of `M` be killed by a
positive power of the ideal `I`.  For a finitely generated ideal `I`, this file shows that the
condition can be checked one element of `I` at a time: `M` is `I`-power torsion exactly when
every element of `M` is killed by some power of each element of `I`.  For a principal ideal
`(f)`, the condition is that every element of `M` is killed by a power of `f`.

AxiomMath characterizes `IsIPowerTorsion` by support (`isIPowerTorsion_iff_support_subset`)
and by localization (`isIPowerTorsion_iff_localization_eq_zero`), but not elementwise; the
implication from the elementwise condition to `IsIPowerTorsion`, for an ideal spanned by a finite
set, is a private lemma there (`isIPowerTorsion_of_forall_pow_smul` in
`StacksFrontier/AlgebraicGeometry/FundamentalGroup/PuncturedSpectrumCohomology.lean`).

For an ideal that is not finitely generated the elementwise condition is a different notion: it
says that the support of `M` lies in `V(I)`, which does not imply `IsIPowerTorsion R M I`.

## Main results

* `isIPowerTorsion_iff_forall_mem_exists_pow_smul_eq_zero`: for `I` finitely generated,
  `IsIPowerTorsion R M I` holds iff every `m : M` and every `a ∈ I` have some `n` with
  `a ^ n • m = 0`.
* `isIPowerTorsion_span_singleton_iff`: `IsIPowerTorsion R M (Ideal.span {f})` holds iff every
  `m : M` has some `n` with `f ^ n • m = 0`.
* `isIPowerTorsion_sup_iff`: for `I` and `J` finitely generated, `M` is `(I ⊔ J)`-power torsion
  iff it is `I`-power torsion and `J`-power torsion.

## References

* [Stacks Project, Tag 05E6](https://stacks.math.columbia.edu/tag/05E6)
-/

variable {R : Type*} [CommRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- For a finitely generated ideal `I`, an `R`-module `M` is `I`-power torsion (AxiomMath's
`IsIPowerTorsion`, Stacks 05E6) iff each element of `M` is killed by some power of each element
of `I`.  Without finite generation the right side describes support in `V(I)` and is weaker than
`IsIPowerTorsion R M I`. -/
theorem isIPowerTorsion_iff_forall_mem_exists_pow_smul_eq_zero {I : Ideal R} (hI : I.FG) :
    IsIPowerTorsion R M I ↔ ∀ m : M, ∀ a ∈ I, ∃ n : ℕ, a ^ n • m = 0 := by
  constructor
  · intro h m a ha
    obtain ⟨n, -, hn⟩ := h m
    exact ⟨n, hn _ (Ideal.pow_mem_pow ha n)⟩
  · intro h m
    have hle : I ≤ (Submodule.span R {m}).annihilator.radical := fun a ha ↦ by
      obtain ⟨n, hn⟩ := h m a ha
      exact ⟨n, (Submodule.mem_annihilator_span_singleton m _).2 hn⟩
    obtain ⟨n, hn⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle hI
    refine ⟨n + 1, n.succ_pos, fun a ha ↦ ?_⟩
    exact (Submodule.mem_annihilator_span_singleton m a).1
      (hn (Ideal.pow_le_pow_right n.le_succ ha))

/-- An `R`-module `M` is `(f)`-power torsion (AxiomMath's `IsIPowerTorsion`, Stacks 05E6) iff
each element of `M` is killed by some power of `f`. -/
theorem isIPowerTorsion_span_singleton_iff (f : R) :
    IsIPowerTorsion R M (Ideal.span {f}) ↔ ∀ m : M, ∃ n : ℕ, f ^ n • m = 0 := by
  rw [isIPowerTorsion_iff_forall_mem_exists_pow_smul_eq_zero (Submodule.fg_span_singleton f)]
  refine ⟨fun h m ↦ h m f (Ideal.mem_span_singleton_self f), fun h m a ha ↦ ?_⟩
  obtain ⟨b, rfl⟩ := Ideal.mem_span_singleton'.1 ha
  obtain ⟨n, hn⟩ := h m
  exact ⟨n, by rw [mul_pow, mul_smul, hn, smul_zero]⟩

/-- For finitely generated ideals `I` and `J`, an `R`-module is `(I ⊔ J)`-power torsion iff it is
`I`-power torsion and `J`-power torsion: its support lies in `V(I ⊔ J) = V(I) ∩ V(J)`
(AxiomMath's `isIPowerTorsion_iff_support_subset`, Stacks 0953). -/
theorem isIPowerTorsion_sup_iff {I J : Ideal R} (hI : I.FG) (hJ : J.FG) (hIJ : (I ⊔ J).FG) :
    IsIPowerTorsion R M (I ⊔ J) ↔ IsIPowerTorsion R M I ∧ IsIPowerTorsion R M J := by
  rw [isIPowerTorsion_iff_support_subset R M _ hIJ, isIPowerTorsion_iff_support_subset R M _ hI,
    isIPowerTorsion_iff_support_subset R M _ hJ, PrimeSpectrum.zeroLocus_sup,
    Set.subset_inter_iff]
