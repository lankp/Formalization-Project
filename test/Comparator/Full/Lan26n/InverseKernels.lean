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
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.Convolution
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.IdentityKernel
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.InverseKernels

/-!
# The comparator for [Lan26n]: convolution and inverse kernels

The statements of `preprints/Full/Lan26n.lean` on convolution and inverse kernels, proved from the
tagged theorems. This is a part of the solution module `Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open AlgebraicGeometry CategoryTheory
attribute [local instance 10000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {Z₁ Z₂ Z₃ Z₄ : Scheme.{u}} (f₁ : Z₁ ⟶ Spec (.of k))
  (f₂ : Z₂ ⟶ Spec (.of k)) (f₃ : Z₃ ⟶ Spec (.of k)) (f₄ : Z₄ ⟶ Spec (.of k))
  [QuasiCompact f₁] [IsSeparated f₁] [QuasiCompact f₂] [IsSeparated f₂]
  [QuasiCompact f₃] [IsSeparated f₃] [QuasiCompact f₄] [IsSeparated f₄]

/-- **Lemma 3.8 (1)**, by `FieldKernels.convolutionAssoc`. -/
theorem lem_convolution1 :
    Nonempty (bifunctorComp₁₂ (convolutionBifunctor f₁ f₂ f₃) (convolutionBifunctor f₁ f₃ f₄) ≅
      bifunctorComp₂₃ (convolutionBifunctor f₁ f₂ f₄) (convolutionBifunctor f₂ f₃ f₄)) :=
  ⟨DCAG.FieldKernels.convolutionAssoc f₁ f₂ f₃ f₄⟩

/-- **Lemma 3.8 (2, first isomorphism)**, by `FieldKernels.convolutionDiagonal`. -/
theorem lem_convolution2_first_isomorphism :
    Nonempty ((convolutionBifunctor f₁ f₁ f₂).obj
      ⟨diagonalKernel f₁, isQuasicoherent_homology_diagonalKernel f₁⟩ ≅ 𝟭 _) :=
  ⟨DCAG.FieldKernels.convolutionDiagonal f₁ f₂⟩

/-- **Lemma 3.8 (2, second isomorphism)**, by `FieldKernels.diagonalConvolution`. -/
theorem lem_convolution2_second_isomorphism :
    Nonempty ((convolutionBifunctor f₁ f₂ f₂).flip.obj
      ⟨diagonalKernel f₂, isQuasicoherent_homology_diagonalKernel f₂⟩ ≅ 𝟭 _) :=
  ⟨DCAG.FieldKernels.diagonalConvolution f₁ f₂⟩

/-- **Lemma 3.8 (3, composition)**, by `FieldKernels.fourierMukaiComp`. -/
theorem lem_convolution3_composition :
    Nonempty (bifunctorComp₁₂ (fourierMukaiBifunctor f₁ f₂) (fourierMukaiBifunctor f₂ f₃) ≅
      bifunctorComp₂₃ (fourierMukaiBifunctor f₁ f₃) (convolutionBifunctor f₁ f₂ f₃)) :=
  ⟨DCAG.FieldKernels.fourierMukaiComp f₁ f₂ f₃⟩

/-- **Lemma 3.8 (3, diagonal)**, by `FieldKernels.fourierMukaiDiagonal`. -/
theorem lem_convolution3_diagonal :
    Nonempty ((fourierMukaiBifunctor f₁ f₁).flip.obj
      ⟨diagonalKernel f₁, isQuasicoherent_homology_diagonalKernel f₁⟩ ≅ 𝟭 _) :=
  ⟨DCAG.FieldKernels.fourierMukaiDiagonal f₁⟩

end

end

section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.CompleteIntersection (derivedPushforwardStructureSheaf skyscraperObj)
attribute [local instance 100000] HasDerivedCategory.standard

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (b : Z ⟶ Spec (.of k)) [IsProper b]
  {E : DerivedCategory (pullback b b).Modules} (hE : boundedCoherentDerived _ E)
include hE
variable (hId : ∀ z : Z, IsClosed ({z} : Set Z) →
  Nonempty ((fourierMukai b b E).obj (skyscraperObj Z z) ≅ skyscraperObj Z z))
include hId

omit hId in
/-- **Lemma 3.9**, by `FieldKernels.nonempty_iso_diagonal_of_iso_id`. -/
theorem lem_identity_kernel
    (θ : Nonempty ((boundedCoherentDerived Z).ι ⋙ fourierMukai b b E ≅
      (boundedCoherentDerived Z).ι)) :
    Nonempty (E ≅ derivedPushforwardStructureSheaf (pullback.diagonal b)) :=
  DCAG.FieldKernels.nonempty_iso_diagonal_of_iso_id b hE θ

end

end

section

open AlgebraicGeometry CategoryTheory Limits
open DCAG.CompleteIntersection (derivedPushforwardStructureSheaf)
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Proposition 3.10 (first isomorphism)**, by
    `FieldKernels.IsPartnerKernel.nonempty_convolution_rightKernel_iso_diagonal`. -/
theorem prop_inverse_kernels_first_isomorphism :
    Nonempty (fourierMukaiConvolution f₁ f₂ f₁ E (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) ≅
      derivedPushforwardStructureSheaf (pullback.diagonal f₁)) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_convolution_rightKernel_iso_diagonal hE

/-- **Proposition 3.10 (second isomorphism)**, by
    `FieldKernels.IsPartnerKernel.nonempty_rightKernel_convolution_iso_diagonal`. -/
theorem prop_inverse_kernels_second_isomorphism :
    Nonempty (fourierMukaiConvolution f₂ f₁ f₂ (swapKernel f₁ f₂ (rightKernel f₁ f₂ E)) E ≅
      derivedPushforwardStructureSheaf (pullback.diagonal f₂)) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_rightKernel_convolution_iso_diagonal hE

/-- **Proposition 3.11**, by
    `FieldKernels.IsPartnerKernel.nonempty_iso_of_iso_on_boundedCoherentDerived`. -/
theorem prop_uniqueness
    {E' : DerivedCategory (pullback f₁ f₂).Modules} (hE' : boundedCoherentDerived _ E')
    (h : Nonempty ((boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E' ≅
      (boundedCoherentDerived Y₁).ι ⋙ fourierMukai f₁ f₂ E)) : Nonempty (E' ≅ E) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_of_iso_on_boundedCoherentDerived hE hE' h

/-- **Proposition 3.12**, by `FieldKernels.IsPartnerKernel.nonempty_leftKernel_iso_rightKernel`. -/
theorem prop_kernel_duality :
    Nonempty (leftKernel f₁ f₂ E ≅ rightKernel f₁ f₂ E) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_leftKernel_iso_rightKernel hE

end

end

end Lan26n
