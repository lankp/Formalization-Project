/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/ThetaSectionMul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.SheavesOfModules.GradedSectionRing.UnitShiftSectionTensor
public import SchemeTheory.ConstructionsOfSchemes.Constructions.MorphismToProjRatios
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity

/-!
# The addition law of the tensor powers and the product of sections

Let `X` be a scheme and `L` an invertible `𝒪_X`-module.  The addition law
`L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n + m)}` of the integral tensor powers and the product of the graded ring
of sections of `L` agree in nonnegative degrees.

## Main results

* `DCAG.AlgebraicGeometry.ThetaMul.tensorPowModuleAddIso_hom_natCast`: the two addition laws of the
  tensor powers agree.
* `DCAG.AlgebraicGeometry.ThetaMul.mulSections_eq_tensorPowModuleAddIso`: the product of two global
  sections is the image of their pure tensor under the addition law.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open CategoryTheory.MonoidalCategory (tensorPow)
open AlgebraicGeometry
open DCAG.Ample
open DCAG.AlgebraicGeometry.CommonDegreeTwist
open DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen
open DCAG.GradedSections (powAdd powAddIso)
open DCAG.AlgebraicGeometry.ProjChartFromRatios (mulSections secOf globalSection_secOf)
open DCAG.SheafInternalHom (isSheaf_structureRingPresheaf)
open DCAG.SheafOfModules (tensorObjIso tensorSectionsAt)

universe u w

namespace DCAG.AlgebraicGeometry.ThetaMul

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- In nonnegative degrees, the addition law of the integral tensor powers is that of the iterated
tensor products, up to the comparison of the localized tensor product with the tensor product sheaf.
-/
theorem tensorPowModuleAddIso_hom_natCast (n m : ℕ) :
    (tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom
      = (tensorObjIso X.presheaf (isSheaf_structureRingPresheaf X) _ _).inv ≫ powAdd L n m :=
  have h : (AlgebraicGeometry.SheafOfModules.tensorPowAddIso X.presheaf
      (isSheaf_structureRingPresheaf X) L (n : ℤ) (m : ℤ)).hom = powAdd L n m :=
    (congrArg Iso.hom
      (AlgebraicGeometry.SheafOfModules.tensorPowAddIso_natCast X.presheaf
        (isSheaf_structureRingPresheaf X) L n m)).trans
      (DCAG.GradedSections.powAddIso_hom L n m)
  (addIsoSheaf_hom X.presheaf (isSheaf_structureRingPresheaf X) L (n : ℤ) (m : ℤ)).trans
    (congrArg (fun φ ↦ (tensorObjIso X.presheaf (isSheaf_structureRingPresheaf X) _ _).inv ≫ φ) h)

/-- Multiplication by a section `u` of `L^{⊗ n}` is the tensor product with `u` followed by the
addition law. -/
private theorem mulMap_secOf_eq (n m : ℕ) (u : Γ(tensorPow L n, ⊤)) :
    DCAG.GradedSections.mulMap (secOf L u) m
      = ((λ_ (tensorPow L m)).inv ≫ (secOf L u ▷ tensorPow L m) ≫
          (tensorObjIso X.presheaf (isSheaf_structureRingPresheaf X)
            (tensorPow L n) (tensorPow L m)).hom) ≫
        (tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom := by
  have hpow : powAdd L n m
      = (tensorObjIso X.presheaf (isSheaf_structureRingPresheaf X)
          (tensorPow L n) (tensorPow L m)).hom ≫
        (tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom :=
    (Iso.inv_comp_eq _).mp (tensorPowModuleAddIso_hom_natCast X L n m).symm
  exact (DCAG.GradedSections.mulMap_eq (secOf L u) m).trans
    ((congrArg (fun φ ↦ (λ_ (tensorPow L m)).inv ≫ (secOf L u ▷ tensorPow L m) ≫ φ) hpow).trans
      ((congrArg (fun φ ↦ (λ_ (tensorPow L m)).inv ≫ φ) (Category.assoc _ _ _).symm).trans
        (Category.assoc _ _ _).symm))

/-- The product of two global sections of tensor powers of `L` is the image of their pure tensor
under the addition law. -/
theorem mulSections_eq_tensorPowModuleAddIso (n m : ℕ)
    (u : Γ(tensorPow L n, ⊤)) (v : Γ(tensorPow L m, ⊤)) :
    mulSections L u v
      = (tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom.val.app (op (⊤ : X.Opens))
          (tensorSectionsAt X.presheaf (isSheaf_structureRingPresheaf X) (op (⊤ : X.Opens))
            (tensorPow L n) (tensorPow L m) u v) := by
  have hu : ((AlgebraicGeometry.SheafOfModules.unitIso X.presheaf
      (isSheaf_structureRingPresheaf X)).inv ≫ secOf L u).val.app (op (⊤ : X.Opens))
        (1 : X.presheaf.obj (op (⊤ : X.Opens))) = u :=
    globalSection_secOf L u
  exact (congrArg (fun φ ↦ SheafOfModules.Hom.val φ |>.app (op (⊤ : X.Opens)) v)
      (mulMap_secOf_eq X L n m u)).trans
    ((SheafOfModules.comp_val_app_apply _ _ (op (⊤ : X.Opens)) v).trans
      (congrArg
        ((tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom.val.app (op (⊤ : X.Opens)))
        ((DCAG.SheafOfModules.tensorObjIso_hom_val_app_whiskerRight X.presheaf
            (isSheaf_structureRingPresheaf X) (tensorPow L n) (tensorPow L m) (secOf L u)
            (op (⊤ : X.Opens)) v).trans
          (congrArg (fun w ↦ tensorSectionsAt X.presheaf (isSheaf_structureRingPresheaf X)
            (op (⊤ : X.Opens)) (tensorPow L n) (tensorPow L m) w v) hu))))

end DCAG.AlgebraicGeometry.ThetaMul
