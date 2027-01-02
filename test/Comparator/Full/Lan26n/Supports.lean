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
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelFibres
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelSupport
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocus
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PointLocusIso
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.TransformOfPoint

/-!
# The comparator for [Lan26n]: the support of a kernel and its fibres

The statements of `preprints/Full/Lan26n.lean` on the support of a kernel and its fibres, proved
from the tagged theorems. This is a part of the solution module
`Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Lemma 3.13 (1, first claim)**, by
    `FieldKernels.IsPartnerKernel.nonempty_relativeDual_rightKernel_iso`. -/
theorem lem_support1_first_claim :
    have := isNoetherian_of_locallyOfFiniteType f₂
    have := isNoetherian_of_locallyOfFiniteType (pullback.snd f₁ f₂)
    Nonempty ((pullback.snd f₁ f₂).relativeDual (rightKernel f₁ f₂ E) ≅ E) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_relativeDual_rightKernel_iso hE

/-- **Lemma 3.13 (1, second claim)**, by `FieldKernels.IsPartnerKernel.derivedSupp_rightKernel`. -/
theorem lem_support1_second_claim :
    Scheme.Modules.derivedSupp (rightKernel f₁ f₂ E) = Scheme.Modules.derivedSupp E :=
  DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel hE

end

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₁} (hy : IsClosed ({y} : Set Y₁))
include hy

/-- **Lemma 3.13 (2, first factor)**, by
    `FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_fst_eq`. -/
theorem lem_support2_first_factor :
    ∃ v ∈ Scheme.Modules.derivedSupp E, IsClosed ({v} : Set ↥(pullback f₁ f₂)) ∧
      pullback.fst f₁ f₂ v = y :=
  DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_fst_eq hE hy

end

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Lemma 3.13 (2, second factor)**, by
    `FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_snd_eq`. -/
theorem lem_support2_second_factor {y : Y₂} (hy : IsClosed ({y} : Set Y₂)) :
    ∃ v ∈ Scheme.Modules.derivedSupp E, IsClosed ({v} : Set ↥(pullback f₁ f₂)) ∧
      pullback.snd f₁ f₂ v = y :=
  DCAG.FieldKernels.IsPartnerKernel.exists_mem_derivedSupp_snd_eq hE hy

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG DCAG.FieldKernels
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] [IsAlgClosed k] {X Y : Scheme.{u}} (a : X ⟶ Spec (.of k))
  (b : Y ⟶ Spec (.of k)) [LocallyOfFiniteType a] {z : X} (hz : IsClosed ({z} : Set X))

/-- **Lemma 3.14 (1, first claim)**, by `FieldKernels.integralTransformSkyscraperIsoFibre`. -/
theorem lem_fibers1_first_claim (E : DerivedCategory (pullback a b).Modules) :
    Nonempty ((fourierMukai a b E).obj (CompleteIntersection.skyscraperObj X z) ≅
      (Scheme.Modules.derivedPullback (fibreInclusion a b hz)).obj E) :=
  ⟨DCAG.FieldKernels.integralTransformSkyscraperIsoFibre a b hz E⟩

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

/-- **Lemma 3.14 (1, second claim)**, by
    `FieldKernels.IsPartnerKernel.derivedSupp_fourierMukai_skyscraperObj`. -/
theorem lem_fibers1_second_claim :
    Scheme.Modules.derivedSupp ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y)) =
      fibreInclusion f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E :=
  DCAG.FieldKernels.IsPartnerKernel.derivedSupp_fourierMukai_skyscraperObj hE hy

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable [LocallyOfFiniteType f₂] {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- **Lemma 3.14 (2, first claim)**, by `FieldKernels.swapKernelTransformSkyscraperIso`. -/
theorem lem_fibers2_first_claim (A : DerivedCategory (pullback f₁ f₂).Modules) :
    Nonempty ((fourierMukai f₂ f₁ (swapKernel f₁ f₂ A)).obj (skyscraperObj Y₂ y) ≅
      (Scheme.Modules.derivedPullback (fibreInclusionSnd f₁ f₂ hy)).obj A) :=
  ⟨DCAG.FieldKernels.swapKernelTransformSkyscraperIso f₁ f₂ hy A⟩

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- **Lemma 3.14 (2, second claim)**, by
    `FieldKernels.IsPartnerKernel.derivedSupp_rightKernel_fourierMukai_skyscraperObj`. -/
theorem lem_fibers2_second_claim :
    Scheme.Modules.derivedSupp ((fourierMukai f₂ f₁
        (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj (skyscraperObj Y₂ y)) =
      fibreInclusionSnd f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E :=
  DCAG.FieldKernels.IsPartnerKernel.derivedSupp_rightKernel_fourierMukai_skyscraperObj hE hy

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable [LocallyOfFiniteType f₁] {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

/-- **Lemma 3.14 (3, first set and the fibre)**, by
    `FieldKernels.preimageFibreInclusionHomeomorph`. -/
theorem lem_fibers3_first_set_and_fibre (Z : Set ↥(pullback f₁ f₂)) :
    Nonempty (↥(fibreInclusion f₁ f₂ hy ⁻¹' Z) ≃ₜ ↥(Z ∩ pullback.fst f₁ f₂ ⁻¹' {y})) :=
  ⟨DCAG.FieldKernels.preimageFibreInclusionHomeomorph f₁ f₂ hy Z⟩

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₁} (hy : IsClosed ({y} : Set Y₁))

/-- **Lemma 3.14 (3, first set connected)**, by
    `FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusion`. -/
theorem lem_fibers3_first_set_connected :
    _root_.IsConnected (fibreInclusion f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E) :=
  DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusion hE hy

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable [LocallyOfFiniteType f₂] {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- **Lemma 3.14 (3, second set and the fibre)**, by
    `FieldKernels.preimageFibreInclusionSndHomeomorph`. -/
theorem lem_fibers3_second_set_and_fibre (Z : Set ↥(pullback f₁ f₂)) :
    Nonempty (↥(fibreInclusionSnd f₁ f₂ hy ⁻¹' Z) ≃ₜ ↥(Z ∩ pullback.snd f₁ f₂ ⁻¹' {y})) :=
  ⟨DCAG.FieldKernels.preimageFibreInclusionSndHomeomorph f₁ f₂ hy Z⟩

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k] {Y₁ Y₂ : Scheme.{u}} (f₁ : Y₁ ⟶ Spec (.of k))
  (f₂ : Y₂ ⟶ Spec (.of k))
variable {f₁ f₂} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE
variable {y : Y₂} (hy : IsClosed ({y} : Set Y₂))

/-- **Lemma 3.14 (3, second set connected)**, by
    `FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusionSnd`. -/
theorem lem_fibers3_second_set_connected :
    _root_.IsConnected (fibreInclusionSnd f₁ f₂ hy ⁻¹' Scheme.Modules.derivedSupp E) :=
  DCAG.FieldKernels.IsPartnerKernel.isConnected_preimage_fibreInclusionSnd hE hy

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels DCAG.FieldKernels.IsPartnerKernel

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
variable [IsAlgClosed k]

/-- **Proposition 3.15 (1, second claim)**, by
    `FieldKernels.IsPartnerKernel.mem_pointLocusFst_iff`. -/
theorem prop_locus1_second_claim {y : Y₁} (hy : IsClosed ({y} : Set Y₁)) :
    y ∈ hE.pointLocusFst ↔ ∃ y' : Y₂, IsClosed ({y'} : Set Y₂) ∧ ∃ m : ℤ,
      Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ y) ≅ (skyscraperObj Y₂ y')⟦m⟧) :=
  DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_iff hE hy

/-- **Proposition 3.15 (1, last claim)**, by
    `FieldKernels.IsPartnerKernel.mem_pointLocusSnd_iff`. -/
theorem prop_locus1_last_claim {y : Y₂} (hy : IsClosed ({y} : Set Y₂)) :
    y ∈ hE.pointLocusSnd ↔ ∃ y' : Y₁, IsClosed ({y'} : Set Y₁) ∧ ∃ m : ℤ,
      Nonempty ((fourierMukai f₂ f₁ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E))).obj
        (skyscraperObj Y₂ y) ≅ (skyscraperObj Y₁ y')⟦m⟧) :=
  DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusSnd_iff hE hy

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.CompleteIntersection
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels DCAG.FieldKernels.IsPartnerKernel

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂] [IsAlgClosed k]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)

include hE in
/-- **Proposition 3.15 (2) and (3)**, by `FieldKernels.IsPartnerKernel.exists_iso_pointLocus`. -/
theorem prop_locus_two_and_three :
    ∃ (φ : hE.pointLocusFst.toScheme ≅ hE.pointLocusSnd.toScheme)
      (w : (φ.hom ≫ hE.pointLocusSnd.ι) ≫ f₂ = hE.pointLocusFst.ι ≫ f₁)
      (L : hE.pointLocusFst.toScheme.Modules)
      (s : LocallyConstant hE.pointLocusFst.toScheme ℤ),
      DCAG.SheafOfModules.IsInvertible hE.pointLocusFst.toScheme.presheaf
        hE.pointLocusFst.toScheme.ringCatSheaf.2 L ∧
      Nonempty ((Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ hE.pointLocusFst.ι)).obj
        E ≅
        (Scheme.Modules.derivedPushforward
          (pullback.lift (f := hE.pointLocusFst.ι ≫ f₁) (g := f₂) (𝟙 _)
          (φ.hom ≫ hE.pointLocusSnd.ι) (by simp [w]))).obj
            (Scheme.Modules.locallyConstantShift L s)) ∧
      (∀ y, IsClosed ({y} : Set hE.pointLocusFst.toScheme) →
        Nonempty ((fourierMukai f₁ f₂ E).obj (skyscraperObj Y₁ (hE.pointLocusFst.ι y)) ≅
          (skyscraperObj Y₂ (hE.pointLocusSnd.ι (φ.hom y)))⟦s y⟧)) ∧
      Scheme.Modules.derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' hE.pointLocusFst =
        Scheme.Modules.derivedSupp E ∩ pullback.snd f₁ f₂ ⁻¹' hE.pointLocusSnd ∧
      Scheme.Modules.derivedSupp E ∩ pullback.fst f₁ f₂ ⁻¹' hE.pointLocusFst =
        Set.range (pullback.lift hE.pointLocusFst.ι (φ.hom ≫ hE.pointLocusSnd.ι) w.symm) :=
  DCAG.FieldKernels.IsPartnerKernel.exists_iso_pointLocus hE

end

end

end Lan26n
