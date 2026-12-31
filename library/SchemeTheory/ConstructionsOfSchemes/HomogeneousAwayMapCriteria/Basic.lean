/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/HomogeneousAwayMapCriteria/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjAwayBaseChange.Basic

/-!
# Injectivity and surjectivity of `𝒜_{(f)} → ℬ_{(g f)}`

A graded ring map `g : 𝒜 →+*ᵍ ℬ` and a homogeneous `f ∈ 𝒜 d` induce the map
`HomogeneousLocalization.Away.map g f` on degree-zero localizations.  Its elements are the fractions
`a / fⁿ` with `a` of degree `n • d`.

## Main results

* `DCAG.AlgebraicGeometry.HomogeneousAwayMap.awayMk_mem_ker_awayMap_iff`: its kernel.
* `DCAG.AlgebraicGeometry.HomogeneousAwayMap.awayMap_injective_iff`: when it is injective.
* `DCAG.AlgebraicGeometry.HomogeneousAwayMap.awayMap_surjective_iff`: when it is surjective.
-/

@[expose] public section

open HomogeneousLocalization

namespace DCAG.AlgebraicGeometry.HomogeneousAwayMap

variable {ι A σ B τ : Type*} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A]
  [AddCommMonoid ι] [DecidableEq ι] {𝒜 : ι → σ} [GradedRing 𝒜]
  [CommRing B] [SetLike τ B] [AddSubgroupClass τ B] {ℬ : ι → τ} [GradedRing ℬ]

/-- A fraction `a / fⁿ` lies in the kernel of `𝒜_{(f)} → ℬ_{(g f)}` if and only if `g` sends some
`fᵏ a` to zero. -/
theorem awayMk_mem_ker_awayMap_iff (g : 𝒜 →+*ᵍ ℬ) {d : ι} {f : A} (hf : f ∈ 𝒜 d)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    HomogeneousLocalization.Away.mk 𝒜 hf n a ha ∈
        RingHom.ker (HomogeneousLocalization.Away.map g f) ↔
      ∃ k : ℕ, f ^ k * a ∈ RingHom.ker (g : A →+* B) := by
  rw [RingHom.mem_ker, Away.map_mk,
    ProjAwayBaseChange.awayMk_eq_zero_iff ℬ (g.map_mem hf) n (g a) (g.map_mem ha)]
  simp only [RingHom.mem_ker, map_mul, map_pow, RingHom.coe_coe,
    GradedRingHom.coe_toRingHom]

/-- The map `𝒜_{(f)} → ℬ_{(g f)}` is injective if and only if every `a` of a degree `n • d` with
`g a = 0` is annihilated by a power of `f`.  This is the graded form of
`IsLocalization.Away.map_injective_iff`. -/
theorem awayMap_injective_iff (g : 𝒜 →+*ᵍ ℬ) {d : ι} {f : A} (hf : f ∈ 𝒜 d) :
    Function.Injective (HomogeneousLocalization.Away.map g f) ↔
      ∀ (n : ℕ) (a : A), a ∈ 𝒜 (n • d) → g a = 0 → ∃ m : ℕ, f ^ m * a = 0 := by
  constructor
  · intro H n a ha hga
    refine (ProjAwayBaseChange.awayMk_eq_zero_iff 𝒜 hf n a ha).mp (H ?_)
    rw [map_zero]
    exact (awayMk_mem_ker_awayMap_iff g hf n a ha).mpr ⟨0, by simp [hga]⟩
  · intro H
    refine (injective_iff_map_eq_zero _).2 fun z hz ↦ ?_
    obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
    obtain ⟨k, hk⟩ := (awayMk_mem_ker_awayMap_iff g hf n a ha).mp hz
    have hmem : f ^ k * a ∈ 𝒜 ((k + n) • d) := by
      rw [add_smul]
      exact SetLike.mul_mem_graded (SetLike.pow_mem_graded k hf) ha
    obtain ⟨m, hm⟩ := H (k + n) (f ^ k * a) hmem hk
    refine (ProjAwayBaseChange.awayMk_eq_zero_iff 𝒜 hf n a ha).mpr ⟨m + k, ?_⟩
    rw [pow_add, mul_assoc, hm]

/-- The map `𝒜_{(f)} → ℬ_{(g f)}` is surjective if and only if, for every `b` of a degree `n • d`,
some `(g f)ᵏ b` is the image of an element of degree `(k + n) • d`.  This is the graded form of
`IsLocalization.Away.map_surjective_iff`. -/
theorem awayMap_surjective_iff (g : 𝒜 →+*ᵍ ℬ) {d : ι} {f : A} (hf : f ∈ 𝒜 d) :
    Function.Surjective (HomogeneousLocalization.Away.map g f) ↔
      ∀ (n : ℕ) (b : B), b ∈ ℬ (n • d) →
        ∃ (k : ℕ) (a : A), a ∈ 𝒜 ((k + n) • d) ∧ g a = g f ^ k * b := by
  constructor
  · intro H n b hb
    obtain ⟨z, hz⟩ := H (Away.mk ℬ (g.map_mem hf) n b hb)
    obtain ⟨m, x, hx, rfl⟩ := Away.mk_surjective 𝒜 hf z
    rw [Away.map_mk] at hz
    obtain ⟨j, hj⟩ :=
      (ProjAwayBaseChange.awayMk_eq_iff ℬ (g.map_mem hf) m n (g x) b (g.map_mem hx) hb).mp hz
    refine ⟨j + m, f ^ (j + n) * x, ?_, ?_⟩
    · have hdeg : (j + n) • d + m • d = (j + m + n) • d := by
        rw [← add_smul]; congr 1; lia
      exact hdeg ▸ SetLike.mul_mem_graded (SetLike.pow_mem_graded (j + n) hf) hx
    · simp only [map_mul, map_pow, GradedRingHom.coe_toRingHom] at hj ⊢
      rw [← mul_assoc, ← pow_add] at hj
      rw [hj, ← mul_assoc, ← pow_add]
  · intro H w
    obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective ℬ (g.map_mem hf) w
    obtain ⟨k, a, ha, hga⟩ := H n b hb
    refine ⟨Away.mk 𝒜 hf (k + n) a ha, ?_⟩
    rw [Away.map_mk,
      ProjAwayBaseChange.awayMk_eq_iff ℬ (g.map_mem hf) (k + n) n (g a) b (g.map_mem ha) hb]
    refine ⟨0, ?_⟩
    simp only [GradedRingHom.coe_toRingHom, pow_zero, one_mul, hga, pow_add]
    ring

end DCAG.AlgebraicGeometry.HomogeneousAwayMap
