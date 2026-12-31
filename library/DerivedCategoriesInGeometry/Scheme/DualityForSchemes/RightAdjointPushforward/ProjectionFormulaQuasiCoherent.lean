/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RightAdjointPushforward/ProjectionFormulaQuasiCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineConservative
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.ProjectionFormulaMonoidal
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.PullbackComparisonExactPairing

/-!
# The projection formula on `D_QCoh`

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of schemes.  The projection formula
map `K ⊗ᴸ Rf_*E ⟶ Rf_*(Lf^*K ⊗ᴸ E)` given by the monoidal structure of `Lf^*` on `D_QCoh` is
invertible, and so is the projection map of the adjunction `Lf^* ⊣ Rf_*`.

## Main results

* `DCAG.Duality.isIso_projectionFormulaMap_quasiCoherentDerivedPullbackTensorIso`: the projection
  formula map is invertible.
* `DCAG.Duality.isIso_quasiCoherentDerivedAdjunction_projectionMap`: the projection map of
  `Lf^* ⊣ Rf_*` is invertible.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

-- The derived categories in the locally small models, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open scoped CategoryTheory.Prod

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- **The projection formula on `D_QCoh`**: the map `K ⊗ᴸ Rf_*E ⟶ Rf_*(Lf^*K ⊗ᴸ E)` given by the
monoidal structure of `Lf^*` is invertible for `f` quasi-compact and quasi-separated.  See also
[Stacks, Tag 08EU]. -/
theorem isIso_projectionFormulaMap_quasiCoherentDerivedPullbackTensorIso
    [QuasiCompact f] [QuasiSeparated f]
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y) :
    IsIso (projectionFormulaMap f hpush
      (quasiCoherentDerivedPullbackTensorIso f).hom E K) := by
  rw [ProjectionFormulaMonoidal.isIso_projectionFormulaMap_iff f hpush E K]
  exact ProjectionFormulaMonoidal.isIso_adjunctionTensorMap_of_standard f E.obj K.obj
    (ProjectionFormulaMonoidal.isIso_adjunctionTensorMap_standardAdjunction f E.obj K.obj
      (fun i ↦ (SheafOfModules.isQuasicoherent (structureSheafRing X.toRingedSpace)).prop_of_iso
        ((homologyFunctorModelIso (SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) i).app
          E.obj) (E.property i))
      (fun i ↦ (SheafOfModules.isQuasicoherent (structureSheafRing Y.toRingedSpace)).prop_of_iso
        ((homologyFunctorModelIso (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) i).app
          K.obj) (K.property i)))

/-- **The projection map of the adjunction `Lf^* ⊣ Rf_*` on `D_QCoh` is invertible** for `f`
quasi-compact and quasi-separated.  See also [Stacks, Tag 08EU]. -/
theorem isIso_quasiCoherentDerivedAdjunction_projectionMap [QuasiCompact f] [QuasiSeparated f]
    (hpush : ∀ (K : quasiCoherentDerivedCategory X) (i : ℤ),
      ((DerivedCategory.homologyFunctor Y.Modules i).obj
        ((derivedPushforward f).obj K.obj)).IsQuasicoherent)
    (K : quasiCoherentDerivedCategory Y) (M : quasiCoherentDerivedCategory X) :
    IsIso ((quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
      hpush).projectionMap K M) :=
  haveI := isIso_projectionFormulaMap_quasiCoherentDerivedPullbackTensorIso f hpush
  isIso_projectionMap_of_isIso_projectionFormulaMap f hpush _
    (quasiCoherentDerivedPullbackTensorIso_hom_app f) K M

/-- The map `K ⊗ᴸ Rf_*E ⟶ Rf_*(Lf^*K ⊗ᴸ E)` is invertible for `f` quasi-compact and quasi-separated
and `Y` quasi-compact. -/
instance isIso_projectionFormulaMap_of_qcqs [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y]
    (E : quasiCoherentDerivedCategory X) (K : quasiCoherentDerivedCategory Y) :
    IsIso (projectionFormulaMap f (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (quasiCoherentDerivedPullbackTensorIso f).hom E K) :=
  isIso_projectionFormulaMap_quasiCoherentDerivedPullbackTensorIso f _ E K

/-- The projection map of `Lf^* ⊣ Rf_*` is invertible for `f` quasi-compact and quasi-separated and
`Y` quasi-compact. -/
instance isIso_projectionMap_of_qcqs [QuasiCompact f] [QuasiSeparated f] [CompactSpace Y]
    (K : quasiCoherentDerivedCategory Y) (M : quasiCoherentDerivedCategory X) :
    IsIso ((quasiCoherentDerivedAdjunction f (isQuasicoherent_homology_derivedPullback' f)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)).projectionMap K M) :=
  isIso_quasiCoherentDerivedAdjunction_projectionMap f _ K M

end DCAG.Duality
