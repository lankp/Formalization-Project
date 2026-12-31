/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/SecondCentreChart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.AffineChart

/-!
# The charts of an affine blowup given by generators

Let `I` be an ideal of a ring `R` with generators `a i`. The affine blowup algebras `R[I/a i]` cover
the blowup of `Spec R` in `I`, and every element of `R[I/a]` is a fraction `x / a ^ n`, for `x` in
`I ^ n`.

## Main results

* `DCAG.Blowup.iSup_opensRange_specAffineBlowupι_range`
* `DCAG.Blowup.exists_pow_mul_eq_algebraMap`
-/

@[expose] public noncomputable section

open AlgebraicGeometry HomogeneousLocalization Polynomial

universe u

namespace DCAG.Blowup

section Cover

variable {R : Type u} [CommRing R] {I : Ideal R} {ι : Type*} [Finite ι]
  (a : ι → R) (ha : ∀ i, a i ∈ I)

/-- If the elements `a i` generate `I`, then the Rees algebra of `I` is generated over its degree
zero part by the degree-one elements `a i · t`. -/
theorem adjoin_reesGradingZero_range_reesDegOne_eq_top
    (hspan : Ideal.span (Set.range a) = I) :
    Algebra.adjoin (reesGrading I 0) (Set.range fun i ↦ reesDegOne I (ha i)) = ⊤ := by
  cases nonempty_fintype ι
  rw [← adjoin_reesGradingZero_reesGrading_one_eq_top I]
  refine le_antisymm (Algebra.adjoin_mono ?_) (Algebra.adjoin_le ?_)
  · rintro _ ⟨i, rfl⟩
    exact reesDegOne_mem_reesGrading I (ha i)
  · intro f hf
    have hf1 : f ∈ reesGrading I 1 := hf
    have hc : (f : R[X]).coeff 1 ∈ Ideal.span (Set.range a) := by
      rw [hspan]
      simpa using f.2 1
    obtain ⟨r, hr⟩ := Ideal.mem_span_range_iff_exists_fun.mp hc
    have hfe : f = ∑ i, algebraMap R (reesAlgebra I) (r i) * reesDegOne I (ha i) := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum, coe_eq_monomial I hf1, ← hr,
        map_sum (monomial 1 : R →ₗ[R] R[X])]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Subalgebra.coe_mul, coe_reesDegOne]
      change (monomial 1) (r i * a i) = algebraMap R R[X] (r i) * monomial 1 (a i)
      rw [Polynomial.algebraMap_eq, C_mul_monomial]
    rw [hfe]
    refine sum_mem fun i _ ↦ mul_mem ?_ (Algebra.subset_adjoin ⟨i, rfl⟩)
    exact Subalgebra.algebraMap_mem _
      (⟨_, SetLike.algebraMap_mem_graded (reesGrading I) (r i)⟩ : reesGrading I 0)

/-- If the elements `a i` generate `I`, then the basic opens `D₊(a i · t)` cover `Proj` of the
Rees algebra of `I`. -/
theorem iSup_basicOpen_reesDegOne_range_eq_top (hspan : Ideal.span (Set.range a) = I) :
    ⨆ i, Proj.basicOpen (reesGrading I) (reesDegOne I (ha i)) = ⊤ :=
  Proj.iSup_basicOpen_eq_top' _ _ (fun i ↦ ⟨1, reesDegOne_mem_reesGrading I (ha i)⟩)
    (adjoin_reesGradingZero_range_reesDegOne_eq_top a ha hspan)

/-- If the elements `a i` generate `I`, then the affine blowup charts `Spec R[I/a i]` cover `Proj`
of the Rees algebra of `I`. -/
theorem iSup_opensRange_specAffineBlowupι_range (hspan : Ideal.span (Set.range a) = I) :
    ⨆ i, (specAffineBlowupι I (a i) (ha i)).opensRange = ⊤ := by
  simpa only [opensRange_specAffineBlowupι] using
    iSup_basicOpen_reesDegOne_range_eq_top a ha hspan

end Cover

section Fractions

variable {R : Type u} [CommRing R]

/-- If an element `z` of `R[I/a]` is the fraction `x / a ^ n`, then `a ^ n * z = x`. -/
theorem algebraMap_pow_mul_eq_algebraMap (I : Ideal R) (a : R) (z : affineBlowup I a)
    {n : ℕ} {x : R}
    (hz : (z : Localization.Away a)
      = Localization.mk x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a)) :
    algebraMap R (affineBlowup I a) a ^ n * z = algebraMap R (affineBlowup I a) x := by
  apply Subtype.ext
  rw [Subalgebra.coe_mul, Subalgebra.coe_pow, hz]
  change (algebraMap R (Localization.Away a) a) ^ n *
      (Localization.mk x (⟨a ^ n, n, rfl⟩ : Submonoid.powers a) : Localization.Away a)
    = algebraMap R (Localization.Away a) x
  rw [← map_pow, ← Localization.mk_one_eq_algebraMap, ← Localization.mk_one_eq_algebraMap,
    Localization.mk_mul, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
  exact ⟨1, by simp [mul_comm]⟩

/-- For every element `z` of `R[I/a]` there are `n` and `x` in `I ^ n` with `a ^ n * z = x`. -/
theorem exists_pow_mul_eq_algebraMap (I : Ideal R) (a : R) (ha : a ∈ I)
    (z : affineBlowup I a) :
    ∃ (n : ℕ) (x : R), x ∈ I ^ n ∧
      algebraMap R (affineBlowup I a) a ^ n * z = algebraMap R (affineBlowup I a) x := by
  obtain ⟨n, x, hx, hz⟩ := (affineBlowup_mem_iff I a ha (z : Localization.Away a)).mp z.2
  exact ⟨n, x, hx, algebraMap_pow_mul_eq_algebraMap I a z hz⟩

end Fractions

end DCAG.Blowup

end
