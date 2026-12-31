/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/PullbackComparisonExactPairing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedMonoidalUnitors
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparison
public import Preliminaries.Categories.Monoidal.ProjectionFormulaComparisonMap
import all DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonMonoidal

/-!
# The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` at a dualizable object

Let `f : X ⟶ Y` be a morphism of schemes, `a` a right adjoint of `Rf_*` on `D_QCoh`, and `Lf^*` a
monoidal functor.  The projection formula map and the map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` correspond to
those of the monoidal adjunction `Lf^* ⊣ Rf_*`.  Hence the second is invertible when `K` has a dual.

## Main results

* `DCAG.Duality.isIso_projectionMap_of_isIso_projectionFormulaMap`: the projection map of
  `Lf^* ⊣ Rf_*` is invertible if the projection formula map is.
* `DCAG.Duality.compareWithPullbackTensor_eq_comparisonMap`: the map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` is
  the comparison map of `Lf^* ⊣ Rf_*`.
* `DCAG.Duality.isIso_compareWithPullbackTensor_of_exactPairing`: it is invertible when `K` has a
  dual.

## References

* [Stacks Project, Tag 0A9T](https://stacks.math.columbia.edu/tag/0A9T)
-/

-- `D(𝒪_X)` in the locally small model, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open DCAG.Duality.DerivedPushforward
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)
  (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
    ((DerivedCategory.homologyFunctor Y.Modules i).obj
      ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
  (α : quasiCoherentDerivedTensorSwap Y ⋙ quasiCoherentDerivedPullback' f ⟶
      (quasiCoherentDerivedPullback' f).prod (quasiCoherentDerivedPullback' f) ⋙
        quasiCoherentDerivedTensorSwap X)

section Monoidal

open MonoidalCategory Functor.OplaxMonoidal

variable [(quasiCoherentDerivedPullback' f).Monoidal]
  (hα : ∀ P Q : quasiCoherentDerivedCategory Y, α.app (P, Q) =
    (quasiCoherentDerivedPullback' f).map
        (((quasiCoherentDerivedTensorIsoCurriedTensor Y).hom.app Q).app P) ≫
      δ (quasiCoherentDerivedPullback' f) Q P ≫
      ((quasiCoherentDerivedTensorIsoCurriedTensor X).inv.app
        ((quasiCoherentDerivedPullback' f).obj Q)).app
        ((quasiCoherentDerivedPullback' f).obj P))

include hα

/-- The projection map of the adjunction `Lf^* ⊣ Rf_*` is invertible if the projection formula map
formed with `α` is, for `α` given by the monoidal structure of `Lf^*`. -/
theorem isIso_projectionMap_of_isIso_projectionFormulaMap
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (projectionFormulaMap f hpush α E K)]
    (K : quasiCoherentDerivedCategory Y) (E : quasiCoherentDerivedCategory X) :
    IsIso ((quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
      hpush).projectionMap K E) :=
  ((quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
      hpush).isIso_projectionMap_iff _
    (quasiCoherentDerivedTensorIsoCurriedTensor Y) _
    (quasiCoherentDerivedTensorIsoCurriedTensor X) α hα E K).1
    (inferInstanceAs (IsIso (projectionFormulaMap f hpush α E K)))

/-- **The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` is the comparison map of the monoidal adjunction
`Lf^* ⊣ Rf_*`**, up to the identification of `⊗ᴸ` with the tensor product of the monoidal category
`D_QCoh`. -/
theorem compareWithPullbackTensor_eq_comparisonMap
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (projectionFormulaMap f hpush α E K)]
    {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
    (adj : quasiCoherentDerivedPushforward f hpush ⊣ a) (K L : quasiCoherentDerivedCategory Y) :
    haveI := isIso_projectionMap_of_isIso_projectionFormulaMap f hpush α hα
    compareWithPullbackTensor f hpush α adj K L =
      ((quasiCoherentDerivedTensorIsoCurriedTensor X).hom.app
          ((quasiCoherentDerivedPullback' f).obj K)).app (a.obj L) ≫
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
            hpush).comparisonMap adj K L ≫
          a.map (((quasiCoherentDerivedTensorIsoCurriedTensor Y).inv.app K).app L) := by
  have := isIso_projectionMap_of_isIso_projectionFormulaMap f hpush α hα
  have : ∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (adjunctionTensorMap
        (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f) hpush)
        (quasiCoherentDerivedTensorSwap Y) (quasiCoherentDerivedTensorSwap X) α E K) :=
    fun E K ↦ inferInstanceAs (IsIso (projectionFormulaMap f hpush α E K))
  unfold compareWithPullbackTensor projectionFormulaMap
  exact (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
      hpush).homEquiv_inv_adjunctionTensorMap_eq_comparisonMap
    _ (quasiCoherentDerivedTensorIsoCurriedTensor Y) _
    (quasiCoherentDerivedTensorIsoCurriedTensor X) α hα adj K L

/-- **The map `Lf^*K ⊗ᴸ a(L) ⟶ a(K ⊗ᴸ L)` is invertible when `K` has a dual.** See also
[Stacks, Tag 0A9T]. -/
theorem isIso_compareWithPullbackTensor_of_exactPairing
    [∀ (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y),
      IsIso (projectionFormulaMap f hpush α E K)]
    {a : quasiCoherentDerivedCategory Y ⥤ quasiCoherentDerivedCategory X}
    (adj : quasiCoherentDerivedPushforward f hpush ⊣ a) (K K' : quasiCoherentDerivedCategory Y)
    [ExactPairing K K'] (L : quasiCoherentDerivedCategory Y) :
    IsIso (compareWithPullbackTensor f hpush α adj K L) := by
  have := isIso_projectionMap_of_isIso_projectionFormulaMap f hpush α hα
  have := (quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
    hpush).isIso_comparisonMap_of_exactPairing adj K K' L
  rw [compareWithPullbackTensor_eq_comparisonMap f hpush α hα adj K L]
  infer_instance

end Monoidal

end DCAG.Duality

end
