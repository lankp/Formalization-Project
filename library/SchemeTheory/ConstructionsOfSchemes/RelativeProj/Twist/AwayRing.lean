/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/AwayRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.AwayLocalization

/-!
# A degreewise localization of graded rings is a localization

Let `φ : 𝒜 → ℬ` be a graded ring map that is the localization at an element `g` of degree
zero in every degree.  Then `ℬ` is the localization of `𝒜` at `g`.

## Main results

* `DCAG.GradedLocalization.IsAwayDegreewise.exists_pow_mul_eq_map`: every element of `ℬ` is, up to a
  power of `φ g`, in the image of `φ`.
* `DCAG.GradedLocalization.IsAwayDegreewise.mem_primeCompl_of_map_eq`: a prime ideal of `𝒜` and one
  of `ℬ` over it.
-/

@[expose] public section

open HomogeneousLocalization

universe u

namespace DCAG.GradedLocalization

variable {A B : Type u} {σ τ : Type*}
  [CommRing A] [CommRing B] [SetLike σ A] [AddSubgroupClass σ A]
  [SetLike τ B] [AddSubgroupClass τ B]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} [GradedRing 𝒜] [GradedRing ℬ]
  {φ : 𝒜 →+*ᵍ ℬ} {g : A}

namespace IsAwayDegreewise

omit [AddSubgroupClass σ A] [GradedRing 𝒜] in
/-- Every element of `ℬ` is, up to a power of `φ g`, the image of an element of `𝒜`. -/
theorem exists_pow_mul_eq_map (h : IsAwayDegreewise φ g) (y : B) :
    ∃ (k : ℕ) (x : A), φ x = φ g ^ k * y := by
  classical
  choose k x _ hxy using fun i ↦ h.surj i _ (DirectSum.decompose ℬ y i).2
  refine ⟨(DirectSum.decompose ℬ y).support.sup k,
    ∑ i ∈ (DirectSum.decompose ℬ y).support,
      x i * g ^ ((DirectSum.decompose ℬ y).support.sup k - k i), ?_⟩
  calc φ (∑ i ∈ (DirectSum.decompose ℬ y).support,
          x i * g ^ ((DirectSum.decompose ℬ y).support.sup k - k i))
      = ∑ i ∈ (DirectSum.decompose ℬ y).support,
          φ g ^ (DirectSum.decompose ℬ y).support.sup k *
            ((DirectSum.decompose ℬ y i : ℬ i) : B) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [map_mul, map_pow, hxy i, mul_right_comm, ← pow_add,
          Nat.add_sub_cancel' (Finset.le_sup (f := k) hi)]
    _ = φ g ^ (DirectSum.decompose ℬ y).support.sup k * y := by
      rw [← Finset.mul_sum, DirectSum.sum_support_decompose ℬ y]

variable (I : Ideal A) [I.IsPrime] (J : Ideal B) [J.IsPrime]

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The image of `g` lies in no prime ideal of `ℬ`. -/
theorem map_mem_primeCompl (h : IsAwayDegreewise φ g) : φ g ∈ J.primeCompl :=
  fun hmem ↦ Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem J hmem h.isUnit_map)

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- If `φ s = (φ g)ᵐ t` with `t` outside `J`, then `s` lies outside `I`. -/
theorem mem_primeCompl_of_map_eq (h : IsAwayDegreewise φ g)
    (hIJ : I = J.comap φ.toRingHom) {s : A} {m : ℕ} {t : B} (ht : t ∈ J.primeCompl)
    (hs : φ s = φ g ^ m * t) : s ∈ I.primeCompl := by
  subst hIJ
  change φ s ∉ J
  rw [hs]
  exact J.primeCompl.mul_mem (J.primeCompl.pow_mem (h.map_mem_primeCompl J) m) ht

omit [AddSubgroupClass σ A] [AddSubgroupClass τ B] [GradedRing 𝒜] [GradedRing ℬ] in
/-- The element `g` lies outside `I`. -/
theorem mem_primeCompl (h : IsAwayDegreewise φ g) (hIJ : I = J.comap φ.toRingHom) :
    g ∈ I.primeCompl :=
  h.mem_primeCompl_of_map_eq I J hIJ (h.map_mem_primeCompl J) (by rw [pow_zero, one_mul])

end IsAwayDegreewise

end DCAG.GradedLocalization
