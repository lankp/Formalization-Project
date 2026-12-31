/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/TensorComplex/UnitLeftFactorCollapse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import Preliminaries.CohomologyOnSites.InternalHom.FromTheStructureSheaf
public import Preliminaries.CohomologyOnSites.TensorComplex.LocalSections
public import Preliminaries.DerivedCategories.KoszulSymmetric
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalSheafTensorUnitors
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences

/-!
# The total tensor product with the structure sheaf on the left

Let `(C, O)` be a ringed site and let `B` be a complex of `O`-modules. The isomorphism
`Tot(O[0] ⊗_O B) ≅ B` is the left unitor of the monoidal category of complexes of `O`-modules. It
sends `1 ⊗ b` to `b`.

## Main definitions

* `AlgebraicGeometry.RingedSite.structureSheafComplexTensorLeftIso`: the isomorphism.

## Main results

* `AlgebraicGeometry.RingedSite.leftUnitor_inv_f_val_app`: the inverse sends `b` to `1 ⊗ b`.
* `AlgebraicGeometry.RingedSite.leftUnitor_hom_f_val_app_one`: the isomorphism sends `1 ⊗ b` to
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

/-- The inverse of the left unitor `O ⊗_O A ≅ A` sends a section `b` to `1 ⊗ b`. -/
theorem sheafLeftUnitor_inv_val_app (A : SheafOfModules.{u} (ringSheaf X.O)) (W : X.C)
    (b : A.val.obj (op W)) :
    (λ_ A).inv.val.app (op W) b =
      ((sheafificationAdjunction X.O).unit.app
        ((SheafOfModules.unit (ringSheaf X.O)).val ⊗ A.val)).app (op W)
          ((1 : (ringSheaf X.O).obj.obj (op W)) ⊗ₜ[(ringSheaf X.O).obj.obj (op W)] b) := by
  rw [show (λ_ A).inv = (DCAG.SheafOfModules.tensorSheafUnitLeftIso X.O.obj
      (ringSheaf X.O).property A).inv from
    congrArg Iso.inv (SheafOfModules.leftUnitor_sheafTensor_eq_iso X.O A)]
  exact DCAG.SheafOfModules.tensorSheafUnitLeftIso_inv_app X.O.obj (ringSheaf X.O).property A
    (op W) b

variable [(sheafTensor.{u, u, u, u, u} X.O).Additive]
  [∀ A, ((sheafTensor.{u, u, u, u, u} X.O).obj A).Additive]
  [∀ (K₁ K₂ : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ),
    HomologicalComplex.HasMapBifunctor K₁ K₂ (sheafTensor X.O) (ComplexShape.up ℤ)]
  (B : CochainComplex (SheafOfModules.{u} (ringSheaf X.O)) ℤ)

/-- The isomorphism `Tot(O[0] ⊗_O B) ≅ B`. -/
def structureSheafComplexTensorLeftIso :
    ((tensorComplex X.O).obj (structureSheafComplex X)).obj B ≅ B :=
  λ_ B

/-- In degree `r` the inverse of `Tot(O[0] ⊗_O B) ≅ B` is the isomorphism `B^r ≅ O ⊗_O B^r`
followed by the inclusion. -/
theorem leftUnitor_inv_f (r : ℤ) :
    (λ_ B).inv.f r = (λ_ (B.X r)).inv ≫
      HomologicalComplex.ιMapBifunctor (structureSheafComplex X) B (sheafTensor X.O)
          (ComplexShape.up ℤ) 0 r r (by simp) := by
  have h : ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0
          (𝟙_ (SheafOfModules.{u} (ringSheaf X.O)))).inv ▷ B.X r) ≫
      HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit
        (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)) B 0 r r (zero_add r) =
        HomologicalComplex.ιMapBifunctor (structureSheafComplex X) B (sheafTensor X.O)
          (ComplexShape.up ℤ) 0 r r (by simp) :=
    (congrArg (· ≫ HomologicalComplex.ιTensorObj (HomologicalComplex.tensorUnit
      (SheafOfModules.{u} (ringSheaf X.O)) (ComplexShape.up ℤ)) B 0 r r (zero_add r))
      (id_whiskerRight _ _)).trans (Category.id_comp _)
  exact (HomologicalComplex.leftUnitor'_inv B r).trans (congrArg ((λ_ (B.X r)).inv ≫ ·) h)

/-- The inverse of `Tot(O[0] ⊗_O B) ≅ B` sends a section `b` of `B^r` to `1 ⊗ b`. -/
theorem leftUnitor_inv_f_val_app (r : ℤ) (W : X.C) (b : (B.X r).val.obj (op W)) :
    ((λ_ B).inv.f r).val.app (op W) b =
      tensorComplexSection X 0 r r (zero_add r) (structureSheafOne X W) b :=
  ((congrArg (fun φ ↦ φ.val.app (op W) b) (leftUnitor_inv_f X B r)).trans
    (comp_val_app_apply _ _ (op W) b)).trans
      (congrArg ((HomologicalComplex.ιMapBifunctor (structureSheafComplex X) B (sheafTensor X.O)
          (ComplexShape.up ℤ) 0 r r (by simp)).val.app (op W))
        (sheafLeftUnitor_inv_val_app X (B.X r) W b))

/-- The isomorphism `Tot(O[0] ⊗_O B) ≅ B` sends `1 ⊗ b` to `b`. -/
theorem leftUnitor_hom_f_val_app_one (r : ℤ) (W : X.C) (b : (B.X r).val.obj (op W)) :
    ((λ_ B).hom.f r).val.app (op W)
        (tensorComplexSection X 0 r r (zero_add r) (structureSheafOne X W) b) = b :=
  (congrArg (((λ_ B).hom.f r).val.app (op W)) (leftUnitor_inv_f_val_app X B r W b).symm).trans
    ((comp_val_app_apply ((λ_ B).inv.f r) ((λ_ B).hom.f r) (op W) b).symm.trans
      (congrArg (fun φ : B ⟶ B ↦ (φ.f r).val.app (op W) b) (λ_ B).inv_hom_id))

end AlgebraicGeometry.RingedSite

end
