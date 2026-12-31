/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GradedSectionRing/CoherentSectionMul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.LaurentAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.ModulesOnSites.Sheaf.TensorAssociatorSections
public import Preliminaries.SheavesOfModules.GradedSectionRing.CoherentNormalisation
public import SchemeTheory.PropertiesOfSchemes.GradedSectionRing.NatPowerSystem

/-!
# Two products of global sections of tensor powers

Let `L` be an invertible module over a sheaf of commutative rings on a site. The product of sections
of `L^⊗ n` and `L^⊗ m` is defined for morphisms from the unit object, by
`DCAG.Monoidal.PowerSystem.sectionMul`, and for local sections, by
`DCAG.SheafOfModules.TensorPower.mulBilinear`. The two agree.

## Main results

* `DCAG.SheafOfModules.tensorObjIso_hom_val_app_sectionTensor`: the tensor product of two morphisms
  from the unit is the tensor product of the sections that they define.
* `DCAG.SheafOfModules.Invertible.sectionMul_val_app_one`: the two products agree.
* `DCAG.SheafOfModules.Invertible.mulBilinear_natTensorPowCompare`: the comparison of the natural
  with the integer tensor powers is multiplicative.

## Implementation notes

The unit of `(structureSheaf O hO).obj.obj U` and that of `(𝟙_ _).val.obj U` are equal by definition
only, and `rw` fails where both occur; so the proofs are composites of equalities.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe v u w

namespace DCAG.SheafOfModules

open DCAG.SheafOfModules.TensorSheafification (structureSheaf)

attribute [local instance] monoidalCategoryPresheafOfModules symmetricCategoryPresheafOfModules

attribute [local instance_reducible] TensorSheafification.structureSheaf
  CategoryTheory.LocalizedMonoidal CategoryTheory.Localization.Monoidal.toMonoidalCategory

attribute [local implicit_reducible] Tensor.ringSheaf

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (O : Cᵒᵖ ⥤ CommRingCat.{w})
  (hO : Presheaf.IsSheaf J (ringPresheaf O))
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify J AddCommGrpCat.{w}]

attribute [local instance] monoidalCategory braidedCategory symmetricCategory

/-- The inverse of the left unitor of the unit, followed by `tensorObjIso`, is the inverse of
`tensorProductLeftUnitor`. -/
theorem leftUnitor_inv_comp_tensorObjIso_hom :
    (λ_ (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv ≫
        (tensorObjIso O hO (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
          (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).hom
      = (Invertible.tensorProductLeftUnitor O hO
          (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv :=
  (Iso.inv_comp_eq (λ_ (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO))))).mpr
    ((Iso.eq_comp_inv (Invertible.tensorProductLeftUnitor O hO
          (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO))))).mpr
      (tensorObjIso_leftUnitor O hO
        (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))))

/-- The tensor product of two morphisms from the unit, followed by `tensorObjIso`, is the inverse of
`tensorProductLeftUnitor` followed by the tensor product of the two morphisms. -/
theorem sectionTensor_comp_tensorObjIso_hom
    (M N : _root_.SheafOfModules.{w} (structureSheaf O hO))
    (p : 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)) ⟶ M)
    (q : 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)) ⟶ N) :
    DCAG.Monoidal.sectionTensor p q ≫ (tensorObjIso O hO M N).hom
      = (Invertible.tensorProductLeftUnitor O hO
            (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv ≫
          sheafifyTensorHom O hO p q :=
  (Category.assoc (λ_ (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv (p ⊗ₘ q)
        (tensorObjIso O hO M N).hom).trans
    ((congrArg
          (fun φ ↦ (λ_ (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv ≫ φ)
          (tensorObjIso_naturality O hO p q)).trans
      ((Category.assoc (λ_ (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv
            (tensorObjIso O hO (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
              (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).hom
            (sheafifyTensorHom O hO p q)).symm.trans
        (congrArg (fun φ ↦ φ ≫ sheafifyTensorHom O hO p q)
          (leftUnitor_inv_comp_tensorObjIso_hom O hO))))

/-- The inverse of `tensorProductLeftUnitor` maps `1` to `1 ⊗ 1`. -/
theorem tensorProductLeftUnitor_inv_val_app_one (U : Cᵒᵖ) :
    (Invertible.tensorProductLeftUnitor O hO
          (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv.val.app U
        (1 : (structureSheaf O hO).obj.obj U)
      = tensorSectionsAt O hO U (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
          (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
          (1 : (structureSheaf O hO).obj.obj U) (1 : (structureSheaf O hO).obj.obj U) := by
  have hhom : (Invertible.tensorProductLeftUnitor O hO
        (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).hom.val.app U
      (tensorSectionsAt O hO U (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
        (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
        (1 : (structureSheaf O hO).obj.obj U) (1 : (structureSheaf O hO).obj.obj U))
      = (1 : (structureSheaf O hO).obj.obj U) :=
    tensorSections_leftUnitorAt O hO U _ _
  calc (Invertible.tensorProductLeftUnitor O hO
          (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv.val.app U
          (1 : (structureSheaf O hO).obj.obj U)
      = (Invertible.tensorProductLeftUnitor O hO
            (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).inv.val.app U
          ((Invertible.tensorProductLeftUnitor O hO
              (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))).hom.val.app U
            (tensorSectionsAt O hO U (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
              (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
              (1 : (structureSheaf O hO).obj.obj U)
              (1 : (structureSheaf O hO).obj.obj U))) := by rw [hhom]
    _ = tensorSectionsAt O hO U (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
          (𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)))
          (1 : (structureSheaf O hO).obj.obj U)
          (1 : (structureSheaf O hO).obj.obj U) := by
        rw [← SheafOfModules.comp_val_app_apply]
        exact congrArg (fun φ : Invertible.tensorProduct O hO (𝟙_ _) (𝟙_ _) ⟶
          Invertible.tensorProduct O hO (𝟙_ _) (𝟙_ _) ↦ φ.val.app U _) (Iso.hom_inv_id _)

/-- The tensor product of morphisms `p` and `q` from the unit maps `1` to the tensor product of the
sections `p 1` and `q 1`. -/
theorem tensorObjIso_hom_val_app_sectionTensor
    (M N : _root_.SheafOfModules.{w} (structureSheaf O hO))
    (p : 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)) ⟶ M)
    (q : 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)) ⟶ N) (U : Cᵒᵖ) :
    (tensorObjIso O hO M N).hom.val.app U
        ((DCAG.Monoidal.sectionTensor p q).val.app U
          (1 : (structureSheaf O hO).obj.obj U))
      = tensorSectionsAt O hO U M N (p.val.app U (1 : (structureSheaf O hO).obj.obj U))
          (q.val.app U (1 : (structureSheaf O hO).obj.obj U)) :=
  ((congrArg
        (fun φ : 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)) ⟶
            (((DCAG.SheafOfModules.Tensor.sheafTensor
              ⟨O, Presheaf.isSheaf_of_isSheaf_comp _ (O) (forget₂ CommRingCat RingCat) (hO)⟩).obj
                (M)).obj (N)) ↦
          φ.val.app U (1 : (structureSheaf O hO).obj.obj U))
        (sectionTensor_comp_tensorObjIso_hom O hO M N p q)).trans
      (congrArg (fun z ↦ (sheafifyTensorHom O hO p q).val.app U z)
        (tensorProductLeftUnitor_inv_val_app_one O hO U))).trans
    (tensorSections_tensorMapAt O hO U _ M _ N p q
      (1 : (structureSheaf O hO).obj.obj U) (1 : (structureSheaf O hO).obj.obj U))

namespace Invertible

open DCAG.SheafOfModules (IsInvertible)

variable (L : _root_.SheafOfModules.{w} (structureSheaf O hO)) [IsInvertible O hO L]

/-- The multiplication isomorphism of the power system of tensor powers is `tensorObjIso` followed
by `coherentMulIso`. -/
theorem tensorPowerMulIso_hom (a b : ℕ) :
    (tensorPowerMulIso O hO L a b).hom
      = (tensorObjIso O hO (DCAG.SheafOfModules.TensorPower.tensorPower O hO L (a : ℤ))
        (DCAG.SheafOfModules.TensorPower.tensorPower O hO L (b : ℤ))).hom ≫
          (DCAG.SheafOfModules.TensorPower.coherentMulIso O hO L (a : ℤ) (b : ℤ)).hom :=
  (Iso.inv_comp_eq _).mp
    (congrArg Iso.hom (tensorSheafPowerMulIso_eq_coherentMulIso O hO L a b))

/-- The product of morphisms `p` and `q` from the unit to tensor powers of `L` maps `1` to the
product of the sections `p 1` and `q 1`. -/
theorem sectionMul_val_app_one (a b : ℕ) (U : Cᵒᵖ)
    (p : 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)) ⟶
      DCAG.SheafOfModules.TensorPower.tensorPower O hO L (a : ℤ))
    (q : 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)) ⟶
      DCAG.SheafOfModules.TensorPower.tensorPower O hO L (b : ℤ)) :
    ((tensorPowerSystem O hO L).sectionMul p q).val.app U
        (1 : (structureSheaf O hO).obj.obj U)
      = (DCAG.SheafOfModules.TensorPower.mulBilinear O hO L (a : ℤ) (b : ℤ)).app U
          (p.val.app U (1 : (structureSheaf O hO).obj.obj U))
          (q.val.app U (1 : (structureSheaf O hO).obj.obj U)) :=
  (congrArg
        (fun φ : DCAG.SheafOfModules.TensorPower.tensorPower O hO L (a : ℤ) ⊗
          DCAG.SheafOfModules.TensorPower.tensorPower O hO L (b : ℤ) ⟶
            DCAG.SheafOfModules.TensorPower.tensorPower O hO L ((a + b : ℕ) : ℤ) ↦
          φ.val.app U ((DCAG.Monoidal.sectionTensor p q).val.app U
            (1 : (structureSheaf O hO).obj.obj U)))
        (tensorPowerMulIso_hom O hO L a b)).trans
    (congrArg
      (fun z ↦ (DCAG.SheafOfModules.TensorPower.coherentMulIso O hO L
          (a : ℤ) (b : ℤ)).hom.val.app U z)
      (tensorObjIso_hom_val_app_sectionTensor O hO _ _ p q U))

/-- The isomorphisms of the natural with the integer tensor powers of `L` are multiplicative on
local sections. -/
theorem mulBilinear_natTensorPowCompare (a b : ℕ) (U : Cᵒᵖ)
    (s : DCAG.GradedSections.powSections L a) (t : DCAG.GradedSections.powSections L b) :
    (DCAG.SheafOfModules.TensorPower.mulBilinear O hO L (a : ℤ) (b : ℤ)).app U
        ((s ≫ (natTensorPowCompare O hO L a).hom).val.app U
          (1 : (structureSheaf O hO).obj.obj U))
        ((t ≫ (natTensorPowCompare O hO L b).hom).val.app U
          (1 : (structureSheaf O hO).obj.obj U))
      = (DCAG.GradedSections.mul s t ≫ (natTensorPowCompare O hO L (a + b)).hom).val.app U
          (1 : (structureSheaf O hO).obj.obj U) :=
  ((congrArg
      (fun φ : 𝟙_ (_root_.SheafOfModules.{w} (structureSheaf O hO)) ⟶
          DCAG.SheafOfModules.TensorPower.tensorPower O hO L ((a + b : ℕ) : ℤ) ↦
        φ.val.app U (1 : (structureSheaf O hO).obj.obj U))
      (mul_comp_natTensorPowCompare O hO L s t)).trans
    (sectionMul_val_app_one O hO L a b U _ _)).symm

end Invertible

end DCAG.SheafOfModules
