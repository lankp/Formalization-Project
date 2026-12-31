/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/TwistAcyclicRange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.TopDegreeVanishing

/-!
# Twists without direct images

For the structure morphism `f : ℙⁿ_S ⟶ S` with `n ≥ 1` and `-n ≤ d ≤ -1` one has `R^q f_* 𝒪(d) = 0`
for all `q`.

## Main results

* `isZero_rightDerivedPlus_pushforward_twistOver_of_acyclic`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XW
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] HasDerivedCategory.standard

/-- For `f : ℙⁿ_S ⟶ S` with `n ≥ 1` and `-n ≤ d ≤ -1` one has `R^q f_* 𝒪(d) = 0` for all `q`. -/
theorem isZero_rightDerivedPlus_pushforward_twistOver_of_acyclic (m : ℕ) (S : Scheme.{u})
    {d : ℤ} (hd₁ : -((m + 1 : ℕ) : ℤ) ≤ d) (hd₂ : d < 0) (q : ℤ) :
    IsZero (((Scheme.Modules.pushforward (projectiveSpaceOver (m + 1) S ↘ S)).rightDerivedPlus
      q).obj (twistOver (m + 1) S d)) := by
  by_cases hq : q = ((m + 1 : ℕ) : ℤ)
  · subst hq
    exact isZero_rightDerivedPlus_pushforward_twistOver_top_of_lt m S (by lia)
  · by_cases hq0 : q = 0
    · subst hq0
      exact MiddleVanishing.isZero_rightDerivedPlus_pushforward_twistOver_zero_of_neg (m + 1)
        (Nat.succ_pos m) S d hd₂
    · exact MiddleVanishing.isZero_rightDerivedPlus_pushforward_twistOver_of_ne (m + 1) S d q
        hq0 hq

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
