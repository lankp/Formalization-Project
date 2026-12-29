/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TwistTensor/ThetaSectionMul.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.GradedSectionRing.UnitShiftSectionTensor
public import SchemeTheory.ConstructionsOfSchemes.Constructions.CoherentMulSections
public import SchemeTheory.ConstructionsOfSchemes.TwistTensor.ThetaMultiplicativity

/-!
# The addition law of the tensor powers is the product of the graded section ring

Let `X` be a scheme and `L` an invertible `𝒪_X`-module. The tensor powers of `L` carry two
multiplications:

* `DCAG.Ample.tensorPowModuleAddIso`, the addition law `L^{⊗ n} ⊗ L^{⊗ m} ≅ L^{⊗ (n+m)}` on the
  integer powers of [Stacks, Tag 01CU], whose source is the tensor product sheaf of
  [Stacks, Tag 01CA];
* `DCAG.GradedSections.powAdd`, the addition law on the iterated tensor products
  `DCAG.TensorPowers.natTensorPow`, read in the localized monoidal structure
  `DCAG.SheafInternalHom.monoidalCategory`, which is the multiplication of the graded section
  ring of [Stacks, Tag 01CV].

In nonnegative degree they agree, up to the comparison `DCAG.SheafOfModules.tensorObjIso` of the
localized tensor product with the tensor product sheaf.

## Main results

* `DCAG.AlgebraicGeometry.ThetaMul.tensorPowModuleAddIso_hom_natCast`: the addition law of the
  integer tensor powers in nonnegative degree is the addition law of the iterated tensor products,
  conjugated by the comparison of the two tensor products.
* `DCAG.AlgebraicGeometry.ThetaMul.mulSections_eq_tensorPowModuleAddIso`: the product
  `DCAG.AlgebraicGeometry.ProjChartFromRatios.mulSections` of two global sections of nonnegative
  tensor powers is the addition law of Tag 01CU applied to their pure tensor.

## Implementation notes

Both proofs are composites of `Eq.trans` and `congrArg` rather than rewrites: a goal naming the two
addition laws at once mixes the localized tensor product and the tensor product sheaf, and is
type-correct only at default transparency, so the rewriting tactics refuse it. For the same reason
the two objects of `DCAG.SheafOfModules.tensorObjIso` are left to unification: writing them as
`DCAG.TensorPowers.natTensorPow` makes the elaborator look for a monoidal structure at the
`SheafOfModules` spelling of the ring sheaf, where it is not an instance.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Section 01N4](https://stacks.math.columbia.edu/tag/01N4)
* [Stacks Project, Tag 01N5](https://stacks.math.columbia.edu/tag/01N5)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite MonoidalCategory
open AlgebraicGeometry
open DCAG.Ample
open DCAG.AlgebraicGeometry.CommonDegreeTwist
open DCAG.AlgebraicGeometry.ProjTwistTensorPowDegreeOpen
open DCAG.TensorPowers (natTensorPow)
open DCAG.GradedSections (powAdd powAddIso)

universe u w

namespace DCAG.AlgebraicGeometry.ThetaMul

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory

/-- The sheaf condition on the structure presheaf of rings of a scheme. -/
abbrev hStr (X : Scheme.{u}) : Presheaf.IsSheaf (Opens.grothendieckTopology ↥X)
    (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf X.presheaf) :=
  DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X

section Scheme

variable (X : Scheme.{u}) (L : X.Modules) [IsInvertibleModule X L]

/-- The addition law of the integer tensor powers of [Stacks, Tag 01CU], in nonnegative degree, is
the addition law `DCAG.GradedSections.powAdd` of the iterated tensor products, conjugated by the
comparison `DCAG.SheafOfModules.tensorObjIso` of the localized tensor product with the tensor
product sheaf of [Stacks, Tag 01CA]. -/
theorem tensorPowModuleAddIso_hom_natCast (n m : ℕ) :
    (tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom
      = (DCAG.SheafOfModules.tensorObjIso X.presheaf (hStr X) _ _).inv ≫ powAdd L n m :=
  have h : (AlgebraicGeometry.SheafOfModules.tensorPowAddIso X.presheaf (hStr X) L
        (n : ℤ) (m : ℤ)).hom = powAdd L n m :=
    (congrArg Iso.hom
      (AlgebraicGeometry.SheafOfModules.tensorPowAddIso_natCast X.presheaf (hStr X) L n m)).trans
      (DCAG.GradedSections.powAddIso_hom L n m)
  (addIsoSheaf_hom X.presheaf (hStr X) L (n : ℤ) (m : ℤ)).trans
    (congrArg (fun φ => (DCAG.SheafOfModules.tensorObjIso X.presheaf (hStr X) _ _).inv ≫ φ) h)

/-- The product of the graded section ring of [Stacks, Tag 01CV] on global sections is the
addition law of the tensor powers of [Stacks, Tag 01CU], applied to the pure tensor of the two
sections. -/
theorem mulSections_eq_tensorPowModuleAddIso (n m : ℕ)
    (u : Γ(natTensorPow L n, ⊤)) (v : Γ(natTensorPow L m, ⊤)) :
    DCAG.AlgebraicGeometry.ProjChartFromRatios.mulSections L u v
      = (tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom.val.app (op (⊤ : X.Opens))
          (DCAG.SheafOfModules.tensorSectionsAt X.presheaf (hStr X) (op (⊤ : X.Opens))
            (natTensorPow L n) (natTensorPow L m) u v) := by
  have hpow : powAdd L n m
      = (DCAG.SheafOfModules.tensorObjIso X.presheaf (hStr X)
          (natTensorPow L n) (natTensorPow L m)).hom ≫
        (tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom :=
    (Iso.inv_comp_eq _).mp (tensorPowModuleAddIso_hom_natCast X L n m).symm
  have hsplit : DCAG.GradedSections.mulMap
        (DCAG.AlgebraicGeometry.ProjChartFromRatios.secOf L u) m
      = ((λ_ (natTensorPow L m)).inv ≫
          ((DCAG.AlgebraicGeometry.ProjChartFromRatios.secOf L u) ▷ natTensorPow L m) ≫
            (DCAG.SheafOfModules.tensorObjIso X.presheaf (hStr X)
              (natTensorPow L n) (natTensorPow L m)).hom) ≫
        (tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom :=
    (DCAG.GradedSections.mulMap_eq
        (DCAG.AlgebraicGeometry.ProjChartFromRatios.secOf L u) m).trans
      ((congrArg (fun φ => (λ_ (natTensorPow L m)).inv ≫
            ((DCAG.AlgebraicGeometry.ProjChartFromRatios.secOf L u) ▷ natTensorPow L m) ≫ φ)
          hpow).trans
        ((congrArg (fun φ => (λ_ (natTensorPow L m)).inv ≫ φ)
            (Category.assoc _ _ _).symm).trans
          (Category.assoc _ _ _).symm))
  have hu : ((AlgebraicGeometry.SheafOfModules.unitIso X.presheaf (hStr X)).inv ≫
        DCAG.AlgebraicGeometry.ProjChartFromRatios.secOf L u).val.app (op (⊤ : X.Opens))
          (1 : X.presheaf.obj (op (⊤ : X.Opens))) = u :=
    DCAG.AlgebraicGeometry.ProjChartFromRatios.globalSection_secOf L u
  exact (congrArg (fun φ => SheafOfModules.Hom.val φ |>.app (op (⊤ : X.Opens)) v) hsplit).trans
    ((SheafOfModules.comp_val_app_apply _ _ (op (⊤ : X.Opens)) v).trans
      (congrArg
        ((tensorPowModuleAddIso X L (n : ℤ) (m : ℤ)).hom.val.app (op (⊤ : X.Opens)))
        ((DCAG.SheafOfModules.tensorObjIso_hom_val_app_whiskerRight X.presheaf (hStr X)
            (natTensorPow L n) (natTensorPow L m)
            (DCAG.AlgebraicGeometry.ProjChartFromRatios.secOf L u)
            (op (⊤ : X.Opens)) v).trans
          (congrArg (fun w => DCAG.SheafOfModules.tensorSectionsAt X.presheaf (hStr X)
            (op (⊤ : X.Opens)) (natTensorPow L n) (natTensorPow L m) w v) hu))))

end Scheme

end DCAG.AlgebraicGeometry.ThetaMul

end
