/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/TopDegreeVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.AlgebraicGeometry.ProjectiveSpace.Cohomology.TopDegreeVanishing
public import SchemeTheory.CohomologyOfSchemes.MiddleVanishing

/-!
# The top higher direct image of the twists of projective space

For the structure morphism `f : ℙⁿ_S ⟶ S` of the projective space over a scheme `S`, `n ≥ 1`, the
module `Rⁿ f_* 𝒪(d)` vanishes for `d > -n - 1`.

## Main results

* `DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.`
  `isZero_rightDerivedPlus_pushforward_twistOver_top_of_lt`: this vanishing.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XW

## Tags

projective space, twisting sheaf, higher direct image
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage.MiddleVanishing
  (isZero_rightDerivedPlus_pushforward_twistOver_of_isZero)
open DCAG.ProjectiveSpace.Cohomology (isZero_twistCohomology_top_of_lt)

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] HasDerivedCategory.standard

/-- `Rⁿ f_* 𝒪(d) = 0` for `d > -n - 1`, where `f : ℙⁿ_S ⟶ S` is the structure morphism and
`n = m + 1`. -/
theorem isZero_rightDerivedPlus_pushforward_twistOver_top_of_lt (m : ℕ) (S : Scheme.{u}) {d : ℤ}
    (hd : -((m + 1 : ℕ) : ℤ) - 1 < d) :
    IsZero (((Scheme.Modules.pushforward (projectiveSpaceOver (m + 1) S ↘ S)).rightDerivedPlus
      ((m + 1 : ℕ) : ℤ)).obj (twistOver (m + 1) S d)) :=
  isZero_rightDerivedPlus_pushforward_twistOver_of_isZero (m + 1) S d (m + 1)
    fun R _ ↦ isZero_twistCohomology_top_of_lt R m hd

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
