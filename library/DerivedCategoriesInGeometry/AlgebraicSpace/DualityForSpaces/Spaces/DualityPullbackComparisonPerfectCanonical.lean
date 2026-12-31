/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPullbackComparisonPerfectCanonical.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPullbackMonoidal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonPerfect
public import Preliminaries.Categories.Monoidal.ProjectionFormulaDual
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedModuleShift

/-!
# The comparison map at a dualizable object

## Main results

* `AlgebraicGeometry.Space.isIso_quasicoherentDerivedCompareWithPullbackTensor_of_exactPairing`: if
  `K` has a dual in `D_QCoh(𝒪_Y)`, then `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)` is an isomorphism for every `L`.

## References

* [Stacks Project, Tag 0E5Q](https://stacks.math.columbia.edu/tag/0E5Q)
* [Stacks Project, Tag 07A4](https://stacks.math.columbia.edu/tag/07A4)
-/

attribute [-instance] SheafOfModules.hasBinBiprod

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : X ⟶ Y)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)

/-- If `K` has a dual in `D_QCoh(𝒪_Y)`, then `Lf^* K ⊗ a(L) ⟶ a(K ⊗ L)` is an isomorphism for every
`L`. -/
theorem isIso_quasicoherentDerivedCompareWithPullbackTensor_of_exactPairing
    (K K' : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2)
    (p : @ExactPairing _ _ (quasicoherentDerivedMonoidal Y) K K')
    (L : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    IsIso (quasicoherentDerivedCompareWithPullbackTensor f hXqc hXqs hYqs K L) := by
  let := quasicoherentDerivedMonoidal X
  let := quasicoherentDerivedMonoidal Y
  let := quasicoherentDerivedPullbackMonoidal f
  let := p
  let := ExactPairing.map (quasicoherentDerivedModulePullback f) K K'
  let D := quasicoherentDualityData f hXqc hXqs hYqs
  have hπ : ∀ K₀, D.projectionFormulaTwoSquare K₀ =
      ProjectionFormula.projection (quasicoherentDerivedModulePullback f) D.adj K₀ := fun K₀ =>
    NatTrans.ext (funext fun E =>
      ProjectionFormula.adjunctionTensorMap_eq_projection_app _ D.adj
        D.tensorPullbackComparison
        (fun X K => (quasicoherentDerivedPullbackMonoidal_δ f K X).symm) E K₀)
  refine D.isIso_compareWithPullbackTensor_of_mateEquiv
    (quasicoherentDualityAdjunction f hXqc hXqs hYqs)
    (tensorLeftAdjunction ((quasicoherentDerivedModulePullback f).obj K)
      ((quasicoherentDerivedModulePullback f).obj K'))
    (tensorLeftAdjunction K K') ?_ L
  change _ = inv (D.projectionFormulaTwoSquare K)
  apply IsIso.eq_inv_of_inv_hom_id
  rw [hπ K, hπ K']
  exact ProjectionFormula.mateEquiv_projection_comp_projection _ D.adj K K'

end AlgebraicGeometry.Space

end
