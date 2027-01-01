/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ApproximationQcqs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Perfect.InductionPrinciple.QcqsInduction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationSquare
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InductionPrinciple.EnlargementInduction
import Preliminaries.Tags.StacksAttribute

/-!
# Approximation by perfect complexes on a quasi-compact quasi-separated space

**Stacks 08HP.**  Let `S` be a scheme and let `X` be a quasi-compact and quasi-separated
algebraic space over `S`.  Then approximation by perfect complexes holds on `X`.

## Main results

* `AlgebraicGeometry.Space.approximationByPerfectComplexes_of_qcqs`: approximation by perfect
  complexes holds on every quasi-compact quasi-separated algebraic space ([Stacks, Tag 08HP]).

## References

* [Stacks Project, Tag 08HP](https://stacks.math.columbia.edu/tag/08HP)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
* [Stacks Project, Tag 08HM](https://stacks.math.columbia.edu/tag/08HM)
* [Stacks Project, Tag 08HN](https://stacks.math.columbia.edu/tag/08HN)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

attribute [local instance 10000] HasDerivedCategory.standard smallEtaleRingedSite_hasSheafify
  smallEtaleRingedSite_wEqualsLocallyBijective smallEtaleRingedSite_hasSheafify_over
  smallEtaleRingedSite_wEqualsLocallyBijective_over

/-- **Stacks 08HP.**  Let `S` be a scheme and let `X` be a quasi-compact and quasi-separated
algebraic space over `S`.  Then approximation by perfect complexes holds on `X`. -/
@[stacks 08HP]
theorem approximationByPerfectComplexes_of_qcqs
    (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)
    (hXqc : IsQuasiCompactSpace B S hS X) (hXqs : IsAbsolutelyQuasiSeparated B S hS X) :
    ApproximationByPerfectComplexes.{u, u} B S hS X hX := by
  refine qcqs_induction_on_self B S hS ⟨X, hX⟩ hXqc hXqs
    (fun Y _ ↦ ∀ hY : IsAlgebraicSpace B S hS Y,
      ApproximationByPerfectComplexes.{u, u} B S hS Y hY) ?_ ?_ hX
  · intro V hVaff hY
    exact approximationByPerfectComplexes_of_isAffineSpace B S hS V.1.left.1 hY hVaff
  · intro W V U f _ hsq _ hWqs hUqc hVaff hPU _ _ hW
    have hUVqc : IsQuasiCompactSpace B S hS (U.preimage f).toFunctor :=
      isQuasiCompactSpace_of_iso B S hS (Subfunctor.isPullback_preimage f U).isoPullback.symm
        (isQuasiCompactSpace_pullback B S hS U.ι f hsq.isOpenSubspace.1 W.1.left.property
          hUqc hVaff.isQuasiCompactSpace hWqs)
    exact approximationByPerfectComplexes_of_isElementaryDistinguishedSquare B S hS hW U f hsq
      hUqc hVaff hUVqc (hPU hsq.isOpenSubspace.1)

end AlgebraicGeometry.Space
