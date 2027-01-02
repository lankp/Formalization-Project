/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex.GorensteinLocus.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GenericStalkComparison.InducedStalkEquiv.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Equiv.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelFibres.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.SwapKernel.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationFamily.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TranslationTransform.Defs
import SchemeTheory.Schemes.GraphSection.Defs
import Preliminaries.Categories.Monoidal.Cartesian.Translation.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.KernelBifunctors.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedStructureSheaf.Defs
import SchemeTheory.Varieties.FunctionField.AffineChart.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.LocallyConstantShift.Defs
import SchemeTheory.Schemes.Modules.GenericSheaf.Defs
import SchemeTheory.Schemes.Modules.GenericSheaf.Subsheaf.Defs
import SchemeTheory.Schemes.Modules.StalkImage.Defs
import SchemeTheory.GroupoidSchemes.ProductOfPoints.Defs
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Stalks.StalkProduct.Defs
import SchemeTheory.Varieties.BirationalForms.Defs
import SchemeTheory.Varieties.BirationalForms.Pushforward.Defs
import SchemeTheory.Varieties.CanonicalForms.Defs
import SchemeTheory.Varieties.FormGerm.Defs
import SchemeTheory.Varieties.RegularForms.Defs
import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.EvalOne.Defs
import Preliminaries.CommutativeAlgebra.Kaehler.IntegralForms.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.SchemeAdjointKernel.Defs
import SchemeTheory.ToricSchemes.BaseChange.Defs
import SchemeTheory.ToricSchemes.Fans.Defs
import SchemeTheory.ToricSchemes.EquivariantTransfer.Defs
import SchemeTheory.ToricSchemes.FieldDescent.Defs
import SchemeTheory.ToricSchemes.RayGenerator.Defs
import SchemeTheory.ToricSchemes.StableOpen.Defs
import SchemeTheory.ToricSchemes.StableOpen.ModObj.Defs
import SchemeTheory.ToricSchemes.StableOpen.Smul.Defs
import SchemeTheory.ToricSchemes.TorusForm.Character.Defs
import SchemeTheory.ToricSchemes.TorusForm.Defs
import SchemeTheory.ToricSchemes.Variety.Defs
import SchemeTheory.AlgebraicAndFormalGeometry.DerivedCompletionRinged.Basic
import SchemeTheory.PropertiesOfSchemes.RestrictStalkDepth
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.AdjointKernels
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.ProperDualizingComplex
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.SwapKernel

/-!
# The comparator for [Lan26n]: the kernels of the adjoints

The statements of `preprints/Full/Lan26n.lean` on the kernels of the adjoints, proved from the
tagged theorems. This is a part of the solution module `Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open AlgebraicGeometry CategoryTheory
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
variable [QuasiCompact f₂] [QuasiSeparated f₂]

/-- **Remark 3.2**, by `FieldKernels.fourierMukaiSwapKernelNatIso`. -/
theorem remark_3_2 :
    Nonempty (fourierMukaiBifunctor f₂ f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (swapKernelFunctor f₁
    f₂) ≅
      reverseTransformBifunctor f₁ f₂) :=
  ⟨DCAG.FieldKernels.fourierMukaiSwapKernelNatIso f₁ f₂⟩

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.IntegralTransform
    DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard
open DerivedCategoryB (derivedCategoryB)

section

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
variable {f₁ f₂} [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Proposition 3.3 (1)**, by `FieldKernels.IsPartnerKernel.isRelativelyPerfectOver`. -/
theorem prop_kernels1 : IsRelativelyPerfectOver (pullback.fst f₁ f₂) E ∧
    IsRelativelyPerfectOver (pullback.snd f₁ f₂) E :=
  DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver hE

/-- **Proposition 3.3 (2, right adjoint)**, by
    `FieldKernels.IsPartnerKernel.nonempty_adjunction_rightKernel`. -/
theorem prop_kernels2_right_adjoint :
    ∃ (h : ∀ M : (derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₂.Modules)
          (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)
          ((fourierMukai f₁ f₂ E).obj M.obj))
      (h' : ∀ M : (derivedCategoryB (A := Y₂.Modules)
          (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)
          ((fourierMukai f₂ f₁
            (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj M.obj)),
      Nonempty (fourierMukaiOn f₁ f₂ E _ _ h ⊣ fourierMukaiOn f₂ f₁ _ _ _ h') :=
  ⟨_, _, DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_rightKernel hE⟩

/-- **Proposition 3.3 (2, left adjoint)**, by
    `FieldKernels.IsPartnerKernel.nonempty_adjunction_leftKernel`. -/
theorem prop_kernels2_left_adjoint :
    ∃ (h : ∀ M : (derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₂.Modules)
          (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)
          ((fourierMukai f₁ f₂ E).obj M.obj))
      (h' : ∀ M : (derivedCategoryB (A := Y₂.Modules)
          (SheafOfModules.isQuasicoherent Y₂.ringCatSheaf)).FullSubcategory,
        derivedCategoryB (A := Y₁.Modules)
          (SheafOfModules.isQuasicoherent Y₁.ringCatSheaf)
          ((fourierMukai f₂ f₁
            (swapKernel f₁ f₂ (leftKernel f₁ f₂ E))).obj M.obj)),
      Nonempty (fourierMukaiOn f₂ f₁ _ _ _ h' ⊣ fourierMukaiOn f₁ f₂ E _ _ h) :=
  ⟨_, _, DCAG.FieldKernels.IsPartnerKernel.nonempty_adjunction_leftKernel hE⟩

end

end

section

open AlgebraicGeometry CategoryTheory DCAG.FieldKernels
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 10000] AlgebraicGeometry.instQuasiCompactFstScheme

section

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (g : X ⟶ Y) {h : X ⟶ Spec (.of k)}
  (f : Y ⟶ Spec (.of k)) [IsProper g] [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
  [IsSeparated h] [LocallyOfFiniteType h] [QuasiCompact h]
  [AlgebraicGeometry.IsNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

/-- **Proposition 3.3 (2, last claim)**, by
    `FieldKernels.nonempty_twistedStructureSheaf_iso_dualizingComplex`. -/
theorem prop_kernels2_last_claim {k : Type u} [Field k]
    {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) [IsProper f₁]
    [IsProper f₂] :
    have := isNoetherian_of_locallyOfFiniteType f₁
    have := isNoetherian_of_locallyOfFiniteType f₂
    have := isNoetherian_of_locallyOfFiniteType (Limits.pullback.fst f₁ f₂)
    Nonempty ((Limits.pullback.snd f₁ f₂).twistedStructureSheaf.obj ≅
      (Scheme.Modules.derivedPullback (Limits.pullback.fst f₁ f₂)).obj (dualizingComplex f₁)) ∧
    Nonempty ((Limits.pullback.fst f₁ f₂).twistedStructureSheaf.obj ≅
      (Scheme.Modules.derivedPullback (Limits.pullback.snd f₁ f₂)).obj (dualizingComplex f₂)) :=
  DCAG.FieldKernels.nonempty_twistedStructureSheaf_iso_dualizingComplex f₁ f₂

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.IntegralTransform
    DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard
open DerivedCategoryB (derivedCategoryB)

section

variable {S Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S)
variable {f₁ f₂} [AlgebraicGeometry.IsNoetherian S]
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Proposition 3.3 (3, coherence of the right kernel)**, by
    `FieldKernels.IsPartnerKernel.boundedCoherentDerived_rightKernel`. -/
theorem prop_kernels3_coherence_of_right_kernel :
    boundedCoherentDerived _ (rightKernel f₁ f₂ E) :=
  DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_rightKernel hE

/-- **Proposition 3.3 (3, coherence of the left kernel)**, by
    `FieldKernels.IsPartnerKernel.boundedCoherentDerived_leftKernel`. -/
theorem prop_kernels3_coherence_of_left_kernel :
    boundedCoherentDerived _ (leftKernel f₁ f₂ E) :=
  DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_leftKernel hE

/-- **Proposition 3.3 (3, right kernel)**, by
    `FieldKernels.IsPartnerKernel.swapKernel_rightKernel`. -/
theorem prop_kernels3_right_kernel :
    IsPartnerKernel f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) :=
  DCAG.FieldKernels.IsPartnerKernel.swapKernel_rightKernel hE

/-- **Proposition 3.3 (3, left kernel)**, by
    `FieldKernels.IsPartnerKernel.swapKernel_leftKernel`. -/
theorem prop_kernels3_left_kernel :
    IsPartnerKernel f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) :=
  DCAG.FieldKernels.IsPartnerKernel.swapKernel_leftKernel hE

/-- **Proposition 3.3 (3, quasi-inverse of the right kernel)**, by
    `FieldKernels.IsPartnerKernel.nonempty_quasiInverse_rightKernel_boundedCoherentDerived`. -/
theorem prop_kernels3_quasi_inverse_of_right_kernel :
    Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ≅
      (boundedCoherentDerived Y₁).ι) ∧
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ⋙ fourierMukai f₁ f₂ E ≅
      (boundedCoherentDerived Y₂).ι) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_rightKernel_boundedCoherentDerived
    hE

/-- **Proposition 3.3 (3, quasi-inverse of the left kernel)**, by
    `FieldKernels.IsPartnerKernel.nonempty_quasiInverse_leftKernel_boundedCoherentDerived`. -/
theorem prop_kernels3_quasi_inverse_of_left_kernel :
    Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) ≅
      (boundedCoherentDerived Y₁).ι) ∧
    Nonempty ((boundedCoherentDerived Y₂).ι ⋙
        fourierMukai f₂ f₁ (swapKernel f₁ f₂ (leftKernel f₁ f₂ E)) ⋙ fourierMukai f₁ f₂ E ≅
      (boundedCoherentDerived Y₂).ι) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_quasiInverse_leftKernel_boundedCoherentDerived
    hE

/-- **Proposition 3.3 (3, right kernel relatively perfect)**, by
    `FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_rightKernel`. -/
theorem prop_kernels3_right_kernel_relatively_perfect :
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) (rightKernel f₁ f₂ E) ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) (rightKernel f₁ f₂ E) :=
  DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_rightKernel hE

/-- **Proposition 3.3 (3, left kernel relatively perfect)**, by
    `FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_leftKernel`. -/
theorem prop_kernels3_left_kernel_relatively_perfect :
    IsRelativelyPerfectOver (pullback.fst f₁ f₂) (leftKernel f₁ f₂ E) ∧
      IsRelativelyPerfectOver (pullback.snd f₁ f₂) (leftKernel f₁ f₂ E) :=
  DCAG.FieldKernels.IsPartnerKernel.isRelativelyPerfectOver_leftKernel hE

end

end

end Lan26n
