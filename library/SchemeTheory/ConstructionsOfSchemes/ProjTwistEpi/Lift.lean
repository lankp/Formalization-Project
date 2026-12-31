/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjTwistEpi/Lift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import SchemeTheory.ConstructionsOfSchemes.ProjTwistCompare.Twist
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjChain.EventualSurjective

/-!
# Lifting a homogeneous fraction of arbitrary degree past the surjectivity bound

Let `ψ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings that is surjective in all degrees
`≥ N`. On a standard open of `Proj ℬ`, a homogeneous fraction `b / s` of any degree is the image of
a fraction of `𝒜`.

## Main results

* `DCAG.AlgebraicGeometry.ProjTwistEpi.exists_lift_twistGrading`: Let `ψ` be surjective on
  homogeneous components of all degrees `≥ N`, let `b` be a numerator of twisted degree `k` and `s`
  a denominator of degree `k`, and let `g` be homogeneous of positive degree `m`.
* `DCAG.AlgebraicGeometry.ProjTwistEpi.mem_homogeneous_of_mem_integerGrading` and
  `DCAG.AlgebraicGeometry.ProjTwistEpi.mem_integerGrading_of_mem_homogeneous`: the integer-extended
  grading and the grading agree in nonnegative degrees.

## References

* [Stacks Project, Tag 01N0](https://stacks.math.columbia.edu/tag/01N0)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory
open AlgebraicGeometry.ProjectiveSpectrum.Proj

namespace DCAG.AlgebraicGeometry.ProjTwistEpi

universe u w w'

variable {A B : Type u} {σ : Type w} {τ : Type w'}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  (𝒜 : ℕ → σ) (ℬ : ℕ → τ) [GradedRing 𝒜] [GradedRing ℬ]

omit [GradedRing ℬ] in
/-- An element of nonnegative degree of the integer-extended grading is homogeneous of this degree.
-/
theorem mem_homogeneous_of_mem_integerGrading {i : ℤ} (hi : 0 ≤ i) {b : B}
    (hb : b ∈ integerGrading (S := B) ℬ i) : b ∈ ℬ i.toNat := by
  rwa [show i = (i.toNat : ℤ) by lia, integerGrading_natCast,
    mem_homogeneousSubmodule] at hb

omit [GradedRing ℬ] in
/-- A homogeneous element has the same degree in the integer-extended grading. -/
theorem mem_integerGrading_of_mem_homogeneous {i : ℤ} (hi : 0 ≤ i) {b : B}
    (hb : b ∈ ℬ i.toNat) : b ∈ integerGrading (S := B) ℬ i := by
  rwa [show i = (i.toNat : ℤ) by lia, integerGrading_natCast, mem_homogeneousSubmodule]

omit [GradedRing 𝒜] in
/-- Let `ψ` be surjective on homogeneous components of all degrees `≥ N`, let `b` be a numerator of
twisted degree `k` and `s` a denominator of degree `k`, and let `g` be homogeneous of positive
degree `m`. After multiplication by one power of `g`, both lift along `ψ` to a numerator and a
denominator of one degree. -/
theorem exists_lift_twistGrading (ψ : 𝒜 →+*ᵍ ℬ) {N : ℕ}
    (hN : ∀ d, N ≤ d → Function.Surjective (GradedRingHom.gradedAddHom ψ d))
    (n : ℤ) {k : ℕ} {b s : B} (hb : b ∈ twistGrading (S := B) ℬ n (k : ℤ)) (hs : s ∈ ℬ k)
    {m : ℕ} (hm : 0 < m) {g : B} (hg : g ∈ ℬ m) :
    ∃ (j K : ℕ) (β t : A), β ∈ twistGrading (S := A) 𝒜 n (K : ℤ) ∧ t ∈ 𝒜 K ∧
      ψ β = b * g ^ j ∧ ψ t = s * g ^ j := by
  have hNm : N ≤ N * m := Nat.le_mul_of_pos_right N hm
  have hpow : g ^ N ∈ ℬ (N * m) := by
    simpa only [smul_eq_mul] using SetLike.pow_mem_graded N hg
  obtain ⟨t, ht, hte⟩ := DCAG.AlgebraicGeometry.RelativeProjChain.exists_mem_map_eq
    𝒜 ℬ ψ hN (hNm.trans (Nat.le_add_left (N * m) k)) (SetLike.mul_mem_graded hs hpow)
  by_cases hkn : 0 ≤ (k : ℤ) + n
  · have hb' : b ∈ ℬ ((k : ℤ) + n).toNat :=
      mem_homogeneous_of_mem_integerGrading ℬ hkn (by simpa only [twistGrading_apply] using hb)
    obtain ⟨β, hβ, hβe⟩ := DCAG.AlgebraicGeometry.RelativeProjChain.exists_mem_map_eq
      𝒜 ℬ ψ hN (hNm.trans (Nat.le_add_left (N * m) _)) (SetLike.mul_mem_graded hb' hpow)
    refine ⟨N, k + N * m, β, t, ?_, ht, hβe, hte⟩
    have hdeg : (((k + N * m : ℕ) : ℤ) + n).toNat = ((k : ℤ) + n).toNat + N * m := by lia
    rw [twistGrading_apply]
    refine mem_integerGrading_of_mem_homogeneous 𝒜 (by lia) ?_
    rwa [hdeg]
  · have hb0 : b = 0 := by
      rw [twistGrading_apply, integerGrading_neg ℬ _ (by lia)] at hb
      simpa using hb
    refine ⟨N, k + N * m, 0, t, zero_mem _, ht, ?_, hte⟩
    rw [hb0, zero_mul, map_zero]

end DCAG.AlgebraicGeometry.ProjTwistEpi
