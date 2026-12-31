/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExtendScalarsTensorValue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor

/-!
# Extension of scalars of a tensor product and sheafification

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory

universe w v u

namespace DCAG.Sheaves.RingedToposModules

open DCAG.PresheafOfModules.ChangeOfRings

section ExtendScalarsValue

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [J.WEqualsLocallyBijective AddCommGrpCat.{w}] [HasWeakSheafify J AddCommGrpCat.{w}]
  {A₁ A₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : A₁ ⟶ A₂)
  (h₁ : Presheaf.IsSheaf J (ringPresheaf A₁)) (h₂ : Presheaf.IsSheaf J (ringPresheaf A₂))
  [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]

omit [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})] in
/-- The isomorphism of the extension of scalars of `F ⊗ G` with the tensor product of those of `F`
and `G` is the sheafification of the isomorphism for presheaves. -/
theorem extendScalarsSheafifyIso_hom_comp_extendScalarsTensorIso_hom
    (F G : SheafOfModules.{w} (commRingSheaf J A₁ h₁)) :
    (extendScalarsSheafifyIso θ h₁ h₂ (F.val ⊗ G.val)).hom ≫
        (extendScalars J θ h₁ h₂).map ((DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A₁, Presheaf.isSheaf_of_isSheaf_comp _ A₁ (forget₂ CommRingCat RingCat) h₁⟩).hom.app
            (PresheafOfModules.tensorObj F.val G.val)) ≫
        (extendScalarsTensorIso θ h₁ h₂ F G).hom =
      (PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).map
          (changeOfRingsTensorObjIso θ F.val G.val).hom ≫
        (DCAG.SheafOfModules.TensorSheafification.tensorSheafifyIso A₂ h₂
          ((changeOfRings θ).obj F.val) ((changeOfRings θ).obj G.val)).hom ≫
        (DCAG.SheafOfModules.Tensor.sheafificationIso
          ⟨A₂, Presheaf.isSheaf_of_isSheaf_comp _ A₂ (forget₂ CommRingCat RingCat) h₂⟩).hom.app
            ((SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
                PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)).obj
              ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                ((changeOfRings θ).obj F.val)) ⊗
              (SheafOfModules.forget (commRingSheaf J A₂ h₂) ⋙
                PresheafOfModules.restrictScalars (𝟙 (commRingSheaf J A₂ h₂).obj)).obj
              ((PresheafOfModules.sheafification (R := commRingSheaf J A₂ h₂) (𝟙 _)).obj
                ((changeOfRings θ).obj G.val)) : PresheafOfModules.{w} (ringPresheaf A₂)) :=
  extendScalarsSheafifyIso_hom_comp_extendScalarsTensorIso_hom_cancelInv θ h₁ h₂ F G

end ExtendScalarsValue

end DCAG.Sheaves.RingedToposModules
