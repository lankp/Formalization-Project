/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSectionRing/UnitShiftSectionTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic
public import Preliminaries.SheavesOfModules.SectionProduct.MonoidalRightUnitorCompare
public import SchemeTheory.PropertiesOfSchemes.GradedSectionRing.CoherentSectionMul

/-!
# The pure tensor of sections in the localized monoidal structure

## Main results

* `DCAG.SheafOfModules.leftUnitor_inv_eq_sheafOfModulesMonoidal`: the left unitors of the two
  monoidal structures on sheaves of modules agree up to the comparison of their units.
* `DCAG.SheafOfModules.leftUnitor_inv_whiskerRight_tensorObjIso`: for `s : 𝟙 ⟶ A` the composite `M ⟶
  𝟙 ⊗ M ⟶ A ⊗ M ⟶ A ⊗ₛ M` through the left unitors of the two monoidal structures.
* `DCAG.SheafOfModules.tensorProductLeftUnitor_inv_val_app`: the inverse of the fixed left unit
  constraint of the tensor product sheaf sends a section `v` of `M` over `U` to its pure tensor with
  the unit section `1`.
* `DCAG.SheafOfModules.tensorObjIso_hom_val_app_whiskerRight`: for `s : 𝟙 ⟶ A` the composite `M ⟶ 𝟙
  ⊗ M ⟶ A ⊗ M` takes a section `m` to the tensor section of `s` and `m`.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 05NA](https://stacks.math.columbia.edu/tag/05NA)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open AlgebraicGeometry
open DCAG.SheafOfModules.TensorSheafification (structureSheaf)
open AlgebraicGeometry.SheafOfModules (unitIso)

universe v u w

namespace DCAG.SheafOfModules

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

/-- The left unitors of the two monoidal structures on sheaves of modules agree up to the comparison
of their units. -/
theorem leftUnitor_inv_eq_sheafOfModulesMonoidal (M : SheafOfModules.{w} (structureSheaf O hO)) :
    (λ_ M).inv
      = (@MonoidalCategoryStruct.leftUnitor _ _
          (monoidalCategory O hO).toMonoidalCategoryStruct M).inv ≫
        (unitIso O hO).inv ▷ M :=
  have key : ((@MonoidalCategoryStruct.leftUnitor _ _
        (monoidalCategory O hO).toMonoidalCategoryStruct M).inv ≫
      (unitIso O hO).inv ▷ M) ≫ (λ_ M).hom = 𝟙 M :=
    (Category.assoc _ _ _).trans
      ((congrArg (fun φ ↦ (@MonoidalCategoryStruct.leftUnitor _ _
            (monoidalCategory O hO).toMonoidalCategoryStruct M).inv ≫ φ)
          (AlgebraicGeometry.leftUnitor_sheafOfModulesMonoidal_hom O hO M).symm).trans
        (@MonoidalCategoryStruct.leftUnitor _ _
          (monoidalCategory O hO).toMonoidalCategoryStruct M).inv_hom_id)
  ((Iso.comp_hom_eq_id (λ_ M)).mp key).symm

/-- For `s : 𝟙 ⟶ A` the composite `M ⟶ 𝟙 ⊗ M ⟶ A ⊗ M ⟶ A ⊗ₛ M` through the left unitors of the two
monoidal structures. -/
theorem leftUnitor_inv_whiskerRight_tensorObjIso (A M : SheafOfModules.{w} (structureSheaf O hO))
    (s : 𝟙_ (SheafOfModules.{w} (structureSheaf O hO)) ⟶ A) :
    (λ_ M).inv ≫ (s ▷ M) ≫ (tensorObjIso O hO A M).hom
      = (Invertible.tensorProductLeftUnitor O hO M).inv ≫
          sheafifyTensorHom O hO ((unitIso O hO).inv ≫ s) (𝟙 M) := by
  have h4 : (@MonoidalCategoryStruct.leftUnitor _ _
        (monoidalCategory O hO).toMonoidalCategoryStruct M).inv ≫
      (tensorObjIso O hO (SheafOfModules.unit _) M).hom
      = (Invertible.tensorProductLeftUnitor O hO M).inv :=
    (Iso.inv_comp_eq _).mpr ((Iso.comp_inv_eq _).mpr (tensorObjIso_leftUnitor O hO M).symm).symm
  have h3 : (((unitIso O hO).inv ≫ s) ▷ M) ≫ (tensorObjIso O hO A M).hom
      = (tensorObjIso O hO (SheafOfModules.unit _) M).hom ≫
        sheafifyTensorHom O hO ((unitIso O hO).inv ≫ s) (𝟙 M) :=
    (congrArg (fun φ ↦ φ ≫ (tensorObjIso O hO A M).hom)
        (MonoidalCategory.tensorHom_id ((unitIso O hO).inv ≫ s) M).symm).trans
      (tensorObjIso_naturality O hO ((unitIso O hO).inv ≫ s) (𝟙 M))
  have step1 : (λ_ M).inv ≫ (s ▷ M)
      = (@MonoidalCategoryStruct.leftUnitor _ _
          (monoidalCategory O hO).toMonoidalCategoryStruct M).inv ≫
        (((unitIso O hO).inv ≫ s) ▷ M) :=
    (congrArg (fun φ ↦ φ ≫ (s ▷ M)) (leftUnitor_inv_eq_sheafOfModulesMonoidal O hO M)).trans
      ((Category.assoc _ _ _).trans
        (congrArg (fun φ ↦ (@MonoidalCategoryStruct.leftUnitor _ _
            (monoidalCategory O hO).toMonoidalCategoryStruct M).inv ≫ φ)
          (MonoidalCategory.comp_whiskerRight (unitIso O hO).inv s M).symm))
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun φ ↦ φ ≫ (tensorObjIso O hO A M).hom) step1).trans
      ((Category.assoc _ _ _).trans
        ((congrArg (fun φ ↦ (@MonoidalCategoryStruct.leftUnitor _ _
              (monoidalCategory O hO).toMonoidalCategoryStruct M).inv ≫ φ)
            h3).trans
          ((Category.assoc _ _ _).symm.trans
            (congrArg (fun φ ↦ φ ≫ sheafifyTensorHom O hO ((unitIso O hO).inv ≫ s) (𝟙 M))
              h4)))))

/-- The inverse of the fixed left unit constraint of the tensor product sheaf sends a section `v` of
`M` over `U` to its pure tensor with the unit section `1`. -/
theorem tensorProductLeftUnitor_inv_val_app (M : SheafOfModules.{w} (structureSheaf O hO))
    (U : Cᵒᵖ) (v : M.val.obj U) :
    (Invertible.tensorProductLeftUnitor O hO M).inv.val.app U v
      = tensorSectionsAt O hO U
          (SheafOfModules.unit (structureSheaf O hO)) M (1 : O.obj U) v :=
  (congrArg
      ((Invertible.tensorProductLeftUnitor O hO M).inv.val.app U)
      (tensorSections_leftUnitorAt O hO U M v).symm).trans
    ((SheafOfModules.comp_val_app_apply
        (Invertible.tensorProductLeftUnitor O hO M).hom
        (Invertible.tensorProductLeftUnitor O hO M).inv U _).symm.trans
      (congrArg (fun φ ↦ SheafOfModules.Hom.val φ |>.app U _)
        (Invertible.tensorProductLeftUnitor O hO M).hom_inv_id))

/-- For `s : 𝟙 ⟶ A` the composite `M ⟶ 𝟙 ⊗ M ⟶ A ⊗ M` takes a section `m` to the tensor section of
`s` and `m`. -/
theorem tensorObjIso_hom_val_app_whiskerRight (A M : SheafOfModules.{w} (structureSheaf O hO))
    (s : 𝟙_ (SheafOfModules.{w} (structureSheaf O hO)) ⟶ A) (U : Cᵒᵖ) (v : M.val.obj U) :
    ((λ_ M).inv ≫ (s ▷ M) ≫ (tensorObjIso O hO A M).hom).val.app U v
      = tensorSectionsAt O hO U A M
          (((unitIso O hO).inv ≫ s).val.app U (1 : O.obj U)) v :=
  (congrArg (fun φ ↦ SheafOfModules.Hom.val φ |>.app U v)
      (leftUnitor_inv_whiskerRight_tensorObjIso O hO A M s)).trans
    ((SheafOfModules.comp_val_app_apply _ _ U v).trans
      ((congrArg (fun z ↦ (sheafifyTensorHom O hO ((unitIso O hO).inv ≫ s) (𝟙 M)).val.app U z)
          (tensorProductLeftUnitor_inv_val_app O hO M U v)).trans
        (tensorSections_tensorMapAt O hO U _ A M M
          ((unitIso O hO).inv ≫ s) (𝟙 M) (1 : O.obj U) v)))

end DCAG.SheafOfModules

end
