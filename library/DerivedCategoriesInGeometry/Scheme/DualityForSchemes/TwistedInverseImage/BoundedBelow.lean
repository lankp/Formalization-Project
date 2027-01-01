/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImage/BoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Relative.TorIndependentBaseChange
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UniformBoundAnyModel
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointBoundedBelow

/-!
# The twisted inverse image preserves bounded below objects

Let `f : X ⟶ Y` be a morphism of quasi-compact and quasi-separated schemes, and `f^×` the right
adjoint of `Rf_*` on `D_QCoh` ([Stacks, Tag 0A9E]).  There is an integer `N` such that `f^×` maps
objects in degrees `≥ c` to objects in degrees `≥ c - N` ([Stacks, Tag 0A9I]).  So `f^×` maps
`D⁺_QCoh(𝒪_Y)` into `D⁺_QCoh(𝒪_X)`.

## Main results

* `DCAG.Duality.exists_isGE_twistedInverseImage_obj`: the bound `N`.
* `DCAG.Duality.isBoundedBelow_twistedInverseImage_obj`: `f^×` preserves bounded below objects.

## References

* [Stacks Project, Tag 0A9E](https://stacks.math.columbia.edu/tag/0A9E)
* [Stacks Project, Tag 0A9I](https://stacks.math.columbia.edu/tag/0A9I)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [CompactSpace X] [QuasiSeparatedSpace X]
  [CompactSpace Y] [QuasiSeparatedSpace Y]

/-- **The twisted inverse image shifts lower bounds by a bounded amount.** For a morphism
`f : X ⟶ Y` of quasi-compact and quasi-separated schemes there is an integer `N` such that `f^×`
maps objects of `D_QCoh(𝒪_Y)` in degrees `≥ c` to objects in degrees `≥ c - N`. -/
@[stacks 0A9I]
theorem exists_isGE_twistedInverseImage_obj :
    ∃ N : ℤ, ∀ (K : quasiCoherentDerivedCategory Y) (c : ℤ), K.obj.IsGE c →
      ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
        K).obj.IsGE (c - N) := by
  obtain ⟨N, hN⟩ := exists_isLE_derivedPushforward_obj_anyModel.{u} f
  exact ⟨N, fun K c hK ↦ isGE_rightAdjoint_obj f _
    (twistedInverseImageAdjunction f (isQuasicoherent_homology_derivedPushforward_of_qcqs f))
    N hN K c hK⟩

/-- **The twisted inverse image preserves bounded below objects**, [Stacks, Tag 0A9I]: for a
morphism `f : X ⟶ Y` of quasi-compact and quasi-separated schemes, `f^×` maps `D⁺_QCoh(𝒪_Y)` into
`D⁺_QCoh(𝒪_X)`. -/
theorem isBoundedBelow_twistedInverseImage_obj (K : quasiCoherentDerivedCategory Y)
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    DerivedCategoryB.IsBoundedBelow
      ((twistedInverseImage f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).obj
        K).obj := by
  obtain ⟨N, hN⟩ := exists_isGE_twistedInverseImage_obj f
  obtain ⟨n₀, hn₀⟩ := hK
  have := hN K n₀ ((DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hn₀ i hi)
  exact ⟨n₀ - N, fun n hn ↦ DerivedCategory.isZero_of_isGE _ (n₀ - N) n hn⟩

end DCAG.Duality

end
