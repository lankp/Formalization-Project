/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/UnitRightFactorCollapse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOnSites.TensorComplex.UnitLeftFactorCollapse

/-!
# The total tensor product with the structure sheaf on the right

Let `(C, O)` be a ringed site and let `B` be a complex of `O`-modules. The isomorphism
`Tot(B ⊗_O O[0]) ≅ B` is the right unitor of the monoidal category of complexes of `O`-modules. It
sends `b ⊗ 1` to `b`.

## Main definitions

* `AlgebraicGeometry.RingedSite.structureSheafComplexTensorRightIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.rightUnitor_inv_f_val_app`: the inverse sends `b` to `b ⊗ 1`.
* `AlgebraicGeometry.RingedSite.rightUnitor_hom_f_val_app_one`: the isomorphism sends `b ⊗ 1` to
  `b`.

## References

* [Stacks Project, Tag 0FNG](https://stacks.math.columbia.edu/tag/0FNG)
* [Stacks Project, Tag 0A90](https://stacks.math.columbia.edu/tag/0A90)
* [Stacks Project, Tag 06YM](https://stacks.math.columbia.edu/tag/06YM)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory Opposite
open DCAG.SheafOfModules.Tensor

universe u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] ringSheafSectionsCommRing SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

variable (X : RingedSite.{u, u, u})
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- The inverse of the right unitor `A ⊗_O O ≅ A` sends a section `b` to `b ⊗ 1`. -/
theorem sheafRightUnitor_inv_val_app (A : SheafOfModules.{u} (ringSheaf X.O)) (W : X.C)
    (b : A.val.obj (op W)) :
    (ρ_ A).inv.val.app (op W) b =
      ((sheafificationAdjunction X.O).unit.app
        (A.val ⊗ (SheafOfModules.unit (ringSheaf X.O)).val)).app (op W)
          (b ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] (1 : (ringSheaf X.O).obj.obj (op W))) := by
  rw [show (ρ_ A).inv = (DCAG.SheafOfModules.tensorSheafUnitRightIso X.O.obj
      (ringSheaf X.O).property A).inv from
    congrArg Iso.inv (SheafOfModules.rightUnitor_sheafTensor_eq_iso X.O A)]
  exact DCAG.SheafOfModules.tensorSheafUnitRightIso_inv_app X.O.obj (ringSheaf X.O).property A
    (op W) b

variable [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]
  (B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The isomorphism `Tot(B ⊗_O O[0]) ≅ B`. -/
def structureSheafComplexTensorRightIso :
    ((tensorComplex X.O).obj B).obj (structureSheafComplex X) ≅ B :=
  ρ_ B

/-- In degree `r` the inverse of `Tot(B ⊗_O O[0]) ≅ B` is the isomorphism `B^r ≅ B^r ⊗_O O`
followed by the inclusion. -/
theorem rightUnitor_inv_f (r : ℤ) :
    (ρ_ B).inv.f r = (ρ_ (B.X r)).inv ≫
      HomologicalComplex.ιMapBifunctor B (structureSheafComplex X) (sheafTensor X.O)
          (ComplexShape.up ℤ) r 0 r (by simp) := by
  have h : (B.X r ◁ (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (SheafOfModules.{u} (ringSheaf X.O)))).inv) ≫
      HomologicalComplex.ιTensorObj B (HomologicalComplex.tensorUnit
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)) r 0 r (add_zero r) =
        HomologicalComplex.ιMapBifunctor B (structureSheafComplex X) (sheafTensor X.O)
          (ComplexShape.up ℤ) r 0 r (by simp) :=
    (congrArg (· ≫ HomologicalComplex.ιTensorObj B (HomologicalComplex.tensorUnit
      (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)) r 0 r (add_zero r))
      (whiskerLeft_id _ _)).trans (Category.id_comp _)
  exact (HomologicalComplex.rightUnitor'_inv B r).trans (congrArg ((ρ_ (B.X r)).inv ≫ ·) h)

/-- The inverse of `Tot(B ⊗_O O[0]) ≅ B` sends a section `b` of `B^r` to `b ⊗ 1`. -/
theorem rightUnitor_inv_f_val_app (r : ℤ) (W : X.C) (b : (B.X r).val.obj (op W)) :
    ((ρ_ B).inv.f r).val.app (op W) b =
      tensorComplexSection X r 0 r (add_zero r) b (structureSheafOne X W) :=
  ((congrArg (fun φ ↦ φ.val.app (op W) b) (rightUnitor_inv_f X B r)).trans
    (comp_val_app_apply _ _ (op W) b)).trans
      (congrArg ((HomologicalComplex.ιMapBifunctor B (structureSheafComplex X) (sheafTensor X.O)
          (ComplexShape.up ℤ) r 0 r (by simp)).val.app (op W))
        (sheafRightUnitor_inv_val_app X (B.X r) W b))

/-- The isomorphism `Tot(B ⊗_O O[0]) ≅ B` sends `b ⊗ 1` to `b`. -/
theorem rightUnitor_hom_f_val_app_one (r : ℤ) (W : X.C) (b : (B.X r).val.obj (op W)) :
    ((ρ_ B).hom.f r).val.app (op W)
        (tensorComplexSection X r 0 r (add_zero r) b (structureSheafOne X W)) = b :=
  (congrArg (((ρ_ B).hom.f r).val.app (op W)) (rightUnitor_inv_f_val_app X B r W b).symm).trans
    ((comp_val_app_apply ((ρ_ B).inv.f r) ((ρ_ B).hom.f r) (op W) b).symm.trans
      (congrArg (fun φ : B ⟶ B ↦ (φ.f r).val.app (op W) b) (ρ_ B).inv_hom_id))

end AlgebraicGeometry.RingedSite

end
