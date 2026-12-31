/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpaceHigherDirectImage/KoszulTopDegree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Limits.BiproductMatrixFunctor
public import Preliminaries.MoreOnAlgebra.CyclesShortComplex
public import SchemeTheory.CohomologyOfSchemes.MiddleVanishing
public import SchemeTheory.CohomologyOfSchemes.ProjKoszulOverBase.ComplexOverBase

/-!
# Direct images on projective space

## Main definitions

* `push`: the higher direct image `R^q f_*` for `f : ℙⁿ_S ⟶ S`.
* `pullPush`: the functor `R^q f_* p^*` for the projection `p : ℙⁿ_S ⟶ ℙⁿ_ℤ`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01XW
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage

open DCAG.AlgebraicGeometry.ProjKoszulComplex (koszulFamily koszulIndex)
open DCAG.AlgebraicGeometry.ProjKoszulOverBase (koszulOver toProj)
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance 2000] HasDerivedCategory.standard

variable (m : ℕ) (S : Scheme.{u}) (a : ℤ)

/-- The higher direct image `R^q f_*` for the structure morphism `f : ℙⁿ_S ⟶ S`. -/
abbrev push (q : ℕ) : (projectiveSpaceOver (m + 1) S).Modules ⥤ S.Modules :=
  (Scheme.Modules.pushforward (projectiveSpaceOver (m + 1) S ↘ S)).rightDerived q

/-- The functor `R^q f_* p^*` for the projection `p : ℙⁿ_S ⟶ ℙⁿ_ℤ`. -/
abbrev pullPush (q : ℕ) :
    (AlgebraicGeometry.Proj (ProjPolyChart.polyGrading (ULift.{u} ℤ) (m + 1))).Modules ⥤
      S.Modules :=
  Scheme.Modules.pullback (toProj (m + 1) S) ⋙ push m S q

end DCAG.AlgebraicGeometry.ProjectiveSpaceHigherDirectImage
