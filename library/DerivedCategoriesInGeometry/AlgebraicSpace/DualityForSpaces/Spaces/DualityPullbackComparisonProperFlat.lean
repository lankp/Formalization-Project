/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPullbackComparisonProperFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonDevissage
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonPerfectDual
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointDirectSums
import Preliminaries.Tags.StacksAttribute

/-!
# The comparison map for a proper flat morphism of finite presentation

## Main results

* `AlgebraicGeometry.Space.isIso_quasicoherentDerivedCompareWithPullback_app_of_isProper`: for such
  a morphism, `Lf^* K ⊗ a(𝒪_Y) ⟶ a(K)` is an isomorphism for every `K` in `D_QCoh(𝒪_Y)`.

## References

* [Stacks Project, Tag 0E5U](https://stacks.math.columbia.edu/tag/0E5U)
* [Stacks Project, Tag 0E5T](https://stacks.math.columbia.edu/tag/0E5T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `Y` be a quasi-compact quasi-separated algebraic space, `f : X ⟶ Y` a proper flat morphism
of finite presentation, and `a` the right adjoint of `Rf_* : D_QCoh(𝒪_X) ⥤ D_QCoh(𝒪_Y)`. Then `Lf^*
K ⊗ a(𝒪_Y) ⟶ a(K)` is an isomorphism for every `K` in `D_QCoh(𝒪_Y)`. -/
@[stacks 0E5U]
theorem isIso_quasicoherentDerivedCompareWithPullback_app_of_isProper
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1) (hf : IsProper B S hS f.hom)
    (hfl : IsFlat B S hS f.hom) (hfp : IsFinitePresentation B S hS f.hom)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso ((quasicoherentDerivedCompareWithPullback f
      (isQuasiCompactSpace_of_isQuasiCompact B S hS Y.2 hYqc f.hom hfp.2.1)
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS X.2 hYqs hfp.2.2) hYqs).app K) := by
  refine isIso_quasicoherentDerivedCompareWithPullback_app_of_preservesCoproducts f _ _ hYqc hYqs
    (fun I => ?_) (fun K hK => isIso_quasicoherentDerivedCompareWithPullback_app_of_isPerfect f
      _ _ hYqs K hK) K
  unfold quasicoherentDerivedRightAdjoint
  exact preservesCoproducts_rightAdjoint_quasicoherentDerivedPushforward_of_isProper f hYqc hYqs
    hf hfl hfp I

end AlgebraicGeometry.Space

end
