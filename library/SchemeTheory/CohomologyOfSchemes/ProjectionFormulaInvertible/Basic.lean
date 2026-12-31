/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectionFormulaInvertible/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapTensorRight
public import Preliminaries.Categories.Monoidal.InternalHomTransfer
public import Preliminaries.CohomologyOfSheaves.ProjectionFormulaMap.Basic
public import Preliminaries.DerivedCategories.Shift.TensorRightOfShiftedUnit
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Quasicoherent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.Descent.SurjectiveEtaleDescent
public import SchemeTheory.EtaleCohomology.Topologies.SmallEtaleGlobalFunctions
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The projection formula for an invertible module

For a morphism `f : X ⟶ Y` of ringed spaces, a module `G` on `X` and an invertible module `H` on
`Y`, the homomorphism `f_* G ⊗ H ⟶ f_* (G ⊗ f^* H)` is an isomorphism.

## Main definitions

* `projectionFormulaIso`: this isomorphism.

## Main results

* `isIso_projectionFormulaMap`: the homomorphism is an isomorphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01E8, 0FZE
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry
open RingedSpaceModuleAdjunction DCAG.RingedSpace
open scoped CategoryTheory.Prod

universe u

namespace DCAG.ProjectionFormula

attribute [local implicit_reducible] TopCat.Sheaf TopCat.Presheaf.IsSheaf
  AlgebraicGeometry.SheafedSpace.sheaf

/-! ### The projection formula for an invertible module -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The tensor product with an invertible module is an equivalence. -/
private theorem isEquivalence_tensorRightOf_uncurry {Z : RingedSpace.{u, u}}
    (H : SheafOfModules.{u} (structureRingSheaf Z))
    [DCAG.SheafOfModules.IsInvertible Z.sheaf.obj (structureRingSheaf Z).property H] :
    (tensorRightOf (Functor.uncurry.obj
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Z.IsSheaf⟩)) H).IsEquivalence :=
  @Functor.isEquivalence_of_iso _ _ _ _ _ _
    (Functor.tensorRightOfUncurryIso
      (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Z.presheaf, Z.IsSheaf⟩) H).symm
    (DCAG.SheafOfModules.TensorPower.isEquivalence_tensorRightFunctor Z.sheaf.obj
      (structureRingSheaf Z).property H)

/-- For an invertible module `H` the homomorphism `f_* G ⊗ H ⟶ f_* (G ⊗ f^* H)` is an isomorphism.
-/
theorem isIso_projectionFormulaMap (G : SheafOfModules.{u} (structureRingSheaf X))
    (H : SheafOfModules.{u} (structureRingSheaf Y))
    [DCAG.SheafOfModules.IsInvertible Y.sheaf.obj (structureRingSheaf Y).property H] :
    IsIso (projectionFormulaMap' f G H) := by
  have hpull := DCAG.InvertiblePullback.isInvertible_pullback f H
  exact @isIso_adjunctionTensorMap _ _ _ _ _ _ (pullbackAdjunction f)
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨Y.presheaf, Y.IsSheaf⟩))
    (Functor.uncurry.obj (DCAG.SheafOfModules.Tensor.sheafTensor ⟨X.presheaf, X.IsSheaf⟩))
    (comparisonNatTrans f) G H
    (isEquivalence_tensorRightOf_uncurry H) (isEquivalence_tensorRightOf_uncurry _)
    fun M ↦ comparisonNatTrans_app_isIso f (M, H)

/-- The isomorphism `f_* G ⊗ H ≅ f_* (G ⊗ f^* H)` for an invertible module `H`. -/
noncomputable def projectionFormulaIso (G : SheafOfModules.{u} (structureRingSheaf X))
    (H : SheafOfModules.{u} (structureRingSheaf Y))
    [DCAG.SheafOfModules.IsInvertible Y.sheaf.obj (structureRingSheaf Y).property H] :
    ((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor ⟨((Y)).presheaf, ((Y)).IsSheaf⟩))).obj
        ((pushforwardFunctor f).obj G, H) ≅
      (pushforwardFunctor f).obj (((Functor.uncurry.obj
        (DCAG.SheafOfModules.Tensor.sheafTensor ⟨((X)).presheaf, ((X)).IsSheaf⟩))).obj
          (G, (pullbackFunctor f).obj H)) :=
  haveI := isIso_projectionFormulaMap f G H
  asIso (projectionFormulaMap' f G H)

end DCAG.ProjectionFormula
