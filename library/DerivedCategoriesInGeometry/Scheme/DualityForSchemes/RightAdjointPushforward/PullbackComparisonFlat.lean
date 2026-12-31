/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparisonFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.RightAdjointDirectSumsFlat
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekComparisonCharts

/-!
# The map `Lq^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` for a proper flat morphism to an affine scheme

Let `q : A ⟶ B` be a proper flat morphism of finite presentation with `B` affine, and `a` the right
adjoint of `Rq_* : D_QCoh(𝒪_A) ⥤ D_QCoh(𝒪_B)`.  Then `a` commutes with direct sums, and the map
`Lq^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` is invertible for all `K` and `L`.

## Main results

* `DCAG.Duality.isIso_comparisonMap_of_isAffine_of_flat`: this map is invertible.

## References

* [Stacks Project, Tag 0E4K](https://stacks.math.columbia.edu/tag/0E4K)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Duality.DerivedPushforward

universe u

namespace DCAG.Duality

/-- **The map `Lq^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` is invertible for `q : A ⟶ B` proper, flat and of finite
presentation with `B` affine.** See also [Stacks, Tag 0E4K]. -/
theorem isIso_comparisonMap_of_isAffine_of_flat {A B : Scheme.{u}} (q : A ⟶ B) [IsProper q]
    [Flat q] [LocallyOfFinitePresentation q] [IsAffine B] [CompactSpace A] [QuasiSeparatedSpace A]
    (K L : quasiCoherentDerivedCategory B) :
    IsIso ((quasiCoherentDerivedAdjunction q (isQuasicoherent_homology_derivedPullback' q)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs q)).comparisonMap
      (twistedInverseImageAdjunction q (isQuasicoherent_homology_derivedPushforward_of_qcqs q))
        K L) := by
  let e := B.isoSpec
  let q' := q ≫ e.hom
  have hq : q = q' ≫ e.inv := by simp [q']
  have h := isIso_map_comparisonMap_congr hq (𝟭 _) K L
  simp only [Functor.id_map] at h
  rw [h, isIso_comparisonMap_comp_iso_iff q' e.inv]
  exact isIso_comparisonMap_of_specTarget_of_preservesColimitsOfShape q'
    (fun J ↦ preservesColimitsOfShape_rightAdjoint_quasiCoherentDerivedPushforward_of_flat q'
      (twistedInverseImageAdjunction q' _) J) _ _

end DCAG.Duality
