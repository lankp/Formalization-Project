/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/SectionPowerSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.Topology.Specialization.Lifting
public import SchemeTheory.PropertiesOfSchemes.NonvanishingOpen.Basic
public import Preliminaries.ModulesOnSites.Sheaf.SectionPowerMorphism
public import Preliminaries.ModulesOnSites.Sheaf.TwistActionMorphism
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerIntegerCoherence
public import Preliminaries.SheavesOfModules.InverseSection.TensorPowerSection

/-!
# Multiplication by powers of a section on sections

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory Limits Opposite MonoidalCategory
open scoped TensorProduct

universe v u w

namespace DCAG.SheafOfModules.SectionPower

open DCAG.SheafOfModules DCAG.SheafOfModules.TensorSheafification
open DCAG.SheafOfModules.TwistAction

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

omit [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}] in
/-- The morphism `O ⟶ M` of a global section `s` takes `1` to `s`. -/
theorem sheafUnitHomEquiv_symm_app_one (M : SheafOfModules.{w} (structureSheaf O hO))
    (s : M.sections) (U : Cᵒᵖ) :
    (M.unitHomEquiv.symm s).val.app U (1 : O.obj U) = s.eval U := by
  conv_rhs => rw [← M.unitHomEquiv.apply_symm_apply s]
  exact (SheafOfModules.unitHomEquiv_apply_coe M _ U).symm

/-- Multiplication by `σ : O ⟶ N` sends `x` to `x ⊗ σ(1)`. -/
theorem tensorSectionHom_app (F N : SheafOfModules.{w} (structureSheaf O hO))
    (σ : SheafOfModules.unit (structureSheaf O hO) ⟶ N) (U : Cᵒᵖ) (x : F.val.obj U) :
    (DCAG.InverseSection.tensorSectionHom O hO F N σ).val.app U x =
      tensorSectionsAt O hO U F N x (σ.val.app U (1 : O.obj U)) := by
  change ((((DCAG.SheafOfModules.Tensor.sheafTensor.{_, _, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
        (F))).map σ).val.app U
    ((DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso O hO F).inv.val.app U x) = _
  rw [show (DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso O hO F).inv.val.app U x =
      tensorSectionsAt O hO U F (SheafOfModules.unit (structureSheaf O hO)) x
        (1 : O.obj U) from ?_]
  · exact tensorSections_tensorMapAt O hO U F F (SheafOfModules.unit (structureSheaf O hO))
      N (𝟙 F) σ x (1 : O.obj U)
  · have hh : (DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso O hO F).hom.val.app U
        (tensorSectionsAt O hO U F (SheafOfModules.unit (structureSheaf O hO)) x
          (1 : O.obj U)) = x :=
      (tensorLeftFunctorObjUnitIso_hom_app O hO F U x 1).trans (one_smul _ x)
    refine (congrArg
      (fun y ↦ (DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso O hO F).inv.val.app U y)
      hh).symm.trans ?_
    change (((DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso O hO F).hom ≫
      (DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso O hO F).inv).val.app U
      (tensorSectionsAt O hO U F (SheafOfModules.unit (structureSheaf O hO)) x
        (1 : O.obj U))) = _
    exact congrArg (fun morphism ↦ morphism.val.app U
      (tensorSectionsAt O hO U F (SheafOfModules.unit (structureSheaf O hO)) x
        (1 : O.obj U))) (DCAG.SheafOfModules.tensorLeftFunctorObjUnitIso O hO F).hom_inv_id

variable (L : SheafOfModules.{w} (structureSheaf O hO))

/-- Multiplication by a power `t` of a section sends `x` to `x ⊗ t(1)`. -/
theorem sectionPowerAction_app
    [((Tensor.sheafTensor.{_, _, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]
    (F : SheafOfModules.{w} (structureSheaf O hO)) (n : ℤ)
    (t : SheafOfModules.unit (structureSheaf O hO) ⟶ TensorPower.tensorPower O hO L n)
    (U : Cᵒᵖ) (x : F.val.obj U) :
    (sectionPowerAction O hO L F n t).val.app U x =
      tensorSectionsAt O hO U F (TensorPower.tensorPower O hO L n) x
        (t.val.app U (1 : O.obj U)) :=
  tensorSectionHom_app O hO F (TensorPower.tensorPower O hO L n) t U x

section Terminal

variable [HasTerminal C]

/-- Multiplication by a power of a section depends only on its global value. -/
theorem sectionPowerAction_congr
    [((Tensor.sheafTensor.{_, _, w, w, w}
      ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
        L).IsEquivalence]
    (F : SheafOfModules.{w} (structureSheaf O hO)) (n : ℤ)
    {t t' : SheafOfModules.unit (structureSheaf O hO) ⟶ TensorPower.tensorPower O hO L n}
    (h : t.val.app (op (⊤_ C)) (1 : O.obj (op (⊤_ C))) =
      t'.val.app (op (⊤_ C)) (1 : O.obj (op (⊤_ C)))) :
    sectionPowerAction O hO L F n t = sectionPowerAction O hO L F n t' := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  rw [sectionPowerAction_app, sectionPowerAction_app,
    unitHom_app_eq_map O hO _ t U, unitHom_app_eq_map O hO _ t' U, h]

end Terminal

variable [DCAG.SheafOfModules.IsInvertible O hO L]
  [((Tensor.sheafTensor.{_, _, w, w, w}
    ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ O (forget₂ CommRingCat RingCat) hO⟩).flip.obj
      L).IsEquivalence]

/-- Multiplication by `t` and then by `s` is multiplication by their product. -/
theorem sectionPowerAction_comp_actionHom
    (F : SheafOfModules.{w} (structureSheaf O hO)) (n j : ℤ)
    (s : SheafOfModules.unit (structureSheaf O hO) ⟶ TensorPower.tensorPower O hO L n)
    (t : SheafOfModules.unit (structureSheaf O hO) ⟶ TensorPower.tensorPower O hO L j) :
    sectionPowerAction O hO L F j t ≫ twistActionHom O hO L F n j s =
      sectionPowerAction O hO L F (n + j) (tensorPowerMulHom O hO L n j s t) := by
  apply SheafOfModules.hom_ext
  apply PresheafOfModules.hom_ext
  intro U
  ext x
  change (twistActionHom O hO L F n j s).val.app U
    ((sectionPowerAction O hO L F j t).val.app U x) = _
  rw [sectionPowerAction_app, twistActionHom_pure, sectionPowerAction_app, tensorPowerMulHom_apply]

variable [HasTerminal C]

/-- Multiplication by `t` and then by a global section `σ` is multiplication by their product. -/
theorem sectionPowerAction_comp_actionOf
    (F : SheafOfModules.{w} (structureSheaf O hO)) (n j : ℤ)
    (σ : (TensorPower.tensorPower O hO L n).val.obj (op (⊤_ C)))
    (t : SheafOfModules.unit (structureSheaf O hO) ⟶ TensorPower.tensorPower O hO L j) :
    sectionPowerAction O hO L F j t ≫ actionOf O hO L F n j σ =
      sectionPowerAction O hO L F (n + j)
        (tensorPowerMulHom O hO L n j
          (globalSectionHom O hO (TensorPower.tensorPower O hO L n) σ) t) :=
  sectionPowerAction_comp_actionHom O hO L F n j _ t

omit [HasTerminal C] in
/-- The power `s^{n+1}` is `s^n ⊗ s` on `1`. -/
theorem sectionPowerSucc_app_one (s : L.sections) (n : ℤ)
    (t : SheafOfModules.unit (structureSheaf O hO) ⟶ TensorPower.tensorPower O hO L n)
    (U : Cᵒᵖ) :
    (sectionPowerSucc O hO L s n t).val.app U (1 : O.obj U) =
      tensorPowerMulSectionAt O hO U L n 1 (t.val.app U (1 : O.obj U))
        ((TensorPower.tensorPowerOneIso O hO L).inv.val.app U (s.eval U)) := by
  change (TensorPower.tensorPowerSuccIso O hO L n).hom.val.app U
      ((DCAG.InverseSection.tensorSectionHom O hO (TensorPower.tensorPower O hO L n) L
        (L.unitHomEquiv.symm s)).val.app U (t.val.app U (1 : O.obj U))) = _
  rw [tensorSectionHom_app, sheafUnitHomEquiv_symm_app_one]
  change _ = ((TensorPower.coherentMulIso O hO L n 1).hom.val.app U)
    (tensorSectionsAt O hO U (TensorPower.tensorPower O hO L n)
      (TensorPower.tensorPower O hO L 1) (t.val.app U (1 : O.obj U))
      ((TensorPower.tensorPowerOneIso O hO L).inv.val.app U (s.eval U)))
  rw [TensorPower.coherentMulIso_one_right]
  change _ = (TensorPower.tensorPowerSuccIso O hO L n).hom.val.app U
    ((Invertible.tensorProductIso O hO (Iso.refl (TensorPower.tensorPower O hO L n))
      (TensorPower.tensorPowerOneIso O hO L)).hom.val.app U
      (tensorSectionsAt O hO U _ _ (t.val.app U (1 : O.obj U))
        ((TensorPower.tensorPowerOneIso O hO L).inv.val.app U (s.eval U))))
  rw [tensorSections_tensorProductIsoAt]
  congr 2
  symm
  change ((TensorPower.tensorPowerOneIso O hO L).inv ≫
    (TensorPower.tensorPowerOneIso O hO L).hom).val.app U (s.eval U) = _
  rw [Iso.inv_hom_id]
  rfl

end DCAG.SheafOfModules.SectionPower
