/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/Cohomology/TopDegreeVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.SerreComputation

/-!
# The top cohomology of the twists of projective space

Over every ring `R` and for `n ≥ 1`, the group `Hⁿ(ℙⁿ_R, 𝒪(d))` vanishes for `d > -n - 1`.

## Main results

* `DCAG.ProjectiveSpace.Cohomology.isZero_twistCohomology_top_of_lt`: this vanishing.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XU

## Tags

projective space, twisting sheaf, cohomology
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.ProjectiveSpace.Cohomology

/-- `Hⁿ(ℙⁿ_R, 𝒪(d)) = 0` for `d > -n - 1`, where `n = m + 1`. -/
theorem isZero_twistCohomology_top_of_lt (R : Type u) [CommRing R] (m : ℕ) {d : ℤ}
    (hd : -((m + 1 : ℕ) : ℤ) - 1 < d) :
    IsZero (twistCohomology R (m + 1) d (m + 1)) := by
  refine ((serreTwistCohomology R m d).degreeTop).isZero_iff.2 ?_
  have hneg : -d - (((m + 1 : ℕ) : ℤ) + 1) < 0 := by push_cast at hd ⊢; lia
  rw [ModuleCat.isZero_iff_subsingleton, twistChart_eq_bot_of_neg (R := R) (m + 1) hneg]
  refine ⟨fun f g ↦ ?_⟩
  ext x
  obtain rfl : x = 0 := Subsingleton.elim _ _
  simp

end DCAG.ProjectiveSpace.Cohomology
