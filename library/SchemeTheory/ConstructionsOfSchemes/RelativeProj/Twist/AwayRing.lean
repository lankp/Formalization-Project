/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/AwayRing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.AwayLocalization

/-!
# A degreewise localization of graded rings is a localization

Let `φ : 𝒜 →+*ᵍ ℬ` be a homomorphism of nonnegatively graded rings which is, in each degree,
the localization away from a degree-zero element `g` of `𝒜`
(`DCAG.GradedLocalization.IsAwayDegreewise`). This file upgrades that degreewise hypothesis to
the ungraded statement: `ℬ` is the localization of `𝒜` away from `g`.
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
/-- Every element of `ℬ`, not only every homogeneous one, becomes the image of an element of `𝒜`
after multiplication by a power of the image of `g`. -/
public theorem exists_pow_mul_eq_map (h : IsAwayDegreewise φ g) (y : B) :
    ∃ (k : ℕ) (x : A), φ x = φ g ^ k * y := by
  classical
  choose k x _ hxy using fun i => h.surj i _ (DirectSum.decompose ℬ y i).2
  refine ⟨(DirectSum.decompose ℬ y).support.sup k,
    ∑ i ∈ (DirectSum.decompose ℬ y).support,
      x i * g ^ ((DirectSum.decompose ℬ y).support.sup k - k i), ?_⟩
  calc φ (∑ i ∈ (DirectSum.decompose ℬ y).support,
          x i * g ^ ((DirectSum.decompose ℬ y).support.sup k - k i))
      = ∑ i ∈ (DirectSum.decompose ℬ y).support,
          φ g ^ (DirectSum.decompose ℬ y).support.sup k *
            ((DirectSum.decompose ℬ y i : ℬ i) : B) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [map_mul, map_pow, hxy i, mul_right_comm, ← pow_add,
          Nat.add_sub_cancel' (Finset.le_sup (f := k) hi)]
    _ = φ g ^ (DirectSum.decompose ℬ y).support.sup k * y := by
      rw [← Finset.mul_sum, DirectSum.sum_support_decompose ℬ y]

/-- An element of `𝒜` killed by `φ`, not only a homogeneous one, is killed by a power of `g`. -/
public theorem exists_pow_mul_eq_zero (h : IsAwayDegreewise φ g) {a : A} (ha : φ a = 0) :
    ∃ k : ℕ, g ^ k * a = 0 := by
  classical
  choose k hk using fun i => h.torsion i _ (DirectSum.decompose 𝒜 a i).2 (by simp [ha])
  refine ⟨(DirectSum.decompose 𝒜 a).support.sup k, ?_⟩
  nth_rw 2 [← DirectSum.sum_support_decompose 𝒜 a]
  rw [Finset.mul_sum]
  refine Finset.sum_eq_zero fun i hi => ?_
  rw [← Nat.add_sub_cancel' (Finset.le_sup (f := k) hi), pow_add, mul_assoc, mul_left_comm,
    hk i, mul_zero]

end IsAwayDegreewise

end DCAG.GradedLocalization

end
