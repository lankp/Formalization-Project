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
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ConductorCriterion
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.ComponentForms
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.DualizingLattice
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.NormalPartner
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.NotNormalPartner
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.NotPseudoRational

/-!
# The comparator for [Lan26n]: normality of partners

The statements of `preprints/Full/Lan26n.lean` on normality of partners, proved from the tagged
theorems. This is a part of the solution module `Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace AlgebraicGeometry.Scheme.Modules
    DCAG.DerivedTensor.RingedSite
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {U Y₁ Y₂ : Scheme.{u}} [AlgebraicGeometry.IsIntegral U]
  [AlgebraicGeometry.IsIntegral Y₁] {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

-- The statement keeps the hypotheses on `Y₁` that the proof does not use.
set_option linter.unusedVariables false in
/-- **Lemma 4.13**, by `FieldKernels.span_image_stalkImage_eq`. -/
theorem lem_dvr (hE : boundedCoherentDerived (pullback f₁ f₂) E)
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s))
    (θ : ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂))))
    {ψ} (hψ : IsInducedStalkEquiv w θ (-s (genericPoint U)) ψ)
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R] [Algebra R Y₁.functionField]
    [IsFractionRing R Y₁.functionField] {g : Spec (.of R) ⟶ pullback f₁ f₂}
    (hg : Spec.map (CommRingCat.ofHom (algebraMap R Y₁.functionField)) ≫ g = genericGraphPoint w)
    {y₁ : Y₁} (hy₁ : pullback.fst f₁ f₂ (g (IsLocalRing.closedPoint R)) = y₁)
    {y₂ : Y₂} (hy₂ : pullback.snd f₁ f₂ (g (IsLocalRing.closedPoint R)) = y₂) :
    letI : Module R ((dualizingSheaf f₁).presheaf.stalk (genericPoint Y₁)) :=
      .compHom _ (algebraMap R (Y₁.presheaf.stalk (genericPoint Y₁)))
    ∃ h : φ (genericPoint U) ⤳ y₂,
      Submodule.span R (ψ.symm '' (dualizingSheaf f₂).stalkImage h) =
        Submodule.span R
          ((dualizingSheaf f₁).stalkImage (genericPoint_specializes y₁) : Set _) :=
  DCAG.FieldKernels.span_image_stalkImage_eq w hE hL e θ hψ hg hy₁ hy₂

end

end

section

open CategoryTheory
attribute [local instance] HasDerivedCategory.standard
open Dualizing
universe v w

section

variable {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
  {ω : Type u} [AddCommGroup ω] [Module R ω] {n : ℤ}
  {K : Type v} [Field K] [Algebra R K]
  {W : Type w} [AddCommGroup W] [Module R W] [Module K W] [IsScalarTower R K W]

/-- **Lemma 4.14 (1)**, by `Dualizing.injective_evalOne_and_range_le`. -/
theorem lem_conductor1 (hR : ringKrullDim R = 1)
    (hω : IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R ω)))
    (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime K p] (l : ω →ₗ[R] W)
    [IsLocalizedModule p.primeCompl l] :
    Function.Injective (integralClosure.evalOne K l) ∧
      (∀ (c : integralClosure R K), ∀ y ∈ LinearMap.range (integralClosure.evalOne K l),
        (c : K) • y ∈ LinearMap.range (integralClosure.evalOne K l)) ∧
      LinearMap.range (integralClosure.evalOne K l) ≤ LinearMap.range l :=
  Dualizing.injective_evalOne_and_range_le hR hω p l

/-- **Lemma 4.14 (2)**, by `Dualizing.isDiscreteValuationRing_of_range_evalOne_eq`. -/
theorem lem_conductor2 (hR : ringKrullDim R = 1)
    (hω : IsDualizingComplex
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) n).obj (ModuleCat.of R ω)))
    (p : Ideal R) [p.IsPrime] [IsLocalization.AtPrime K p] (l : ω →ₗ[R] W)
    [IsLocalizedModule p.primeCompl l]
    (h : (LinearMap.range (integralClosure.evalOne K l) : Set W) =
      Submodule.span (integralClosure R K) (LinearMap.range l : Set W)) :
    ∃ _ : IsDomain R, IsDiscreteValuationRing R :=
  Dualizing.isDiscreteValuationRing_of_range_evalOne_eq hR hω p l h

end

end

section

open AlgebraicGeometry CategoryTheory Limits Opposite TopologicalSpace AlgebraicGeometry.Scheme
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsProper f]
variable {S' : Scheme.{u}} [IsIntegral S'] (π : S' ⟶ Z) [IsFinite π]

/-- **Lemma 4.15**, by `FieldKernels.exists_stalk_dualizingSheaf_equiv_forms`. -/
theorem lem_component [PerfectField k] [IsNormal S']
    [IsIso (π.stalkMap (genericPoint S'))] (hZ : AlgebraicGeometry.IsCohenMacaulay Z)
    (he : Equidimensional Z) {d : ℕ} (hd : topologicalKrullDim Z = d) :
    letI : Algebra k S'.functionField := algebraStalkOfField k (π ≫ f) (genericPoint S')
    letI (z' : S') : Algebra k (S'.presheaf.stalk z') := algebraStalkOfField k (π ≫ f) z'
    haveI (z' : S') := isScalarTower_algebraStalkOfField k (π ≫ f) z'
    have h (z' : S') : π (genericPoint S') ⤳ π z' := (genericPoint_specializes z').map π.continuous
    ∃ γ : (dualizingSheaf f).presheaf.stalk (π (genericPoint S')) ≃+
        ⋀[S'.functionField]^d Ω[S'.functionField⁄k],
      (∀ (r : Z.presheaf.stalk (π (genericPoint S'))) (w), γ (r • w) =
        (show S'.functionField from π.stalkMap (genericPoint S') r) • γ w) ∧
      (∀ z' : S', ringKrullDim (S'.presheaf.stalk z') = 1 →
        KaehlerDifferential.integralForms k (S'.presheaf.stalk z') S'.functionField d ≤
          Submodule.span (S'.presheaf.stalk z')
            (γ '' (dualizingSheaf f).stalkImage (h z'))) ∧
      ∀ z : Z, π (genericPoint S') ⤳ z → ringKrullDim (Z.presheaf.stalk z) = 1 →
        (∀ z' : S', π z' = z →
          KaehlerDifferential.integralForms k (S'.presheaf.stalk z') S'.functionField d =
            Submodule.span (S'.presheaf.stalk z')
              (γ '' (dualizingSheaf f).stalkImage (h z'))) →
        ∃ _ : IsDomain (Z.presheaf.stalk z), IsDiscreteValuationRing (Z.presheaf.stalk z) :=
  DCAG.FieldKernels.exists_stalk_dualizingSheaf_equiv_forms f π hZ he hd

include f in
/-- **Lemma 4.15 (1)**, by `FieldKernels.ringKrullDim_stalk_eq_one_iff_of_isFinite`. -/
theorem lem_component1_first_sentence [IsIso (π.stalkMap (genericPoint S'))]
    (hd : Equidimensional Z) (z' : S') :
    ringKrullDim (S'.presheaf.stalk z') = 1 ↔ ringKrullDim (Z.presheaf.stalk (π z')) = 1 :=
  DCAG.FieldKernels.ringKrullDim_stalk_eq_one_iff_of_isFinite f π hd z'

end

end

section

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Theorem 4.17**, by `FieldKernels.isNormal_of_isPartnerKernel`. -/
theorem thm_normal_precise [IsAlgClosed k] [IsProper f₁] [IsProper f₂]
    (hE : IsPartnerKernel f₁ f₂ E)
    [IsVariety k f₁] [IsNormal Y₁] {d : ℕ} (hd : topologicalKrullDim Y₁ = d)
    (h : HasPseudoRationalSingularities k f₁ d) (hU : (hE.pointLocusFst : Set Y₁).Nonempty) :
    IsVariety k f₂ ∧ IsNormal Y₂ ∧ Dense (hE.pointLocusSnd : Set Y₂) :=
  DCAG.FieldKernels.isNormal_of_isPartnerKernel hE hd h hU

end

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

/-- **Proposition 4.18**, by `FieldKernels.exists_isPartnerKernel_isNormal_not_isNormal`. -/
theorem prop_not_normal (k : Type u) [Field k] [IsAlgClosed k]
    (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    ∃ (Y₁ Y₂ : Scheme.{u}) (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k))
      (_ : IsProper f₁) (_ : IsProper f₂) (E : DerivedCategory (pullback f₁ f₂).Modules)
      (hE : IsPartnerKernel f₁ f₂ E),
      (IsVariety k f₁ ∧ AlgebraicGeometry.IsProjectiveMorphism f₁ ∧ topologicalKrullDim Y₁ = 2 ∧
        Scheme.IsLocalCompleteIntersectionOver k f₁) ∧
      (IsVariety k f₂ ∧ AlgebraicGeometry.IsProjectiveMorphism f₂ ∧ topologicalKrullDim Y₂ = 2 ∧
        Scheme.IsLocalCompleteIntersectionOver k f₂) ∧
      IsNormal Y₁ ∧ ¬ IsNormal Y₂ ∧ (hE.pointLocusFst : Set Y₁).Nonempty :=
  DCAG.FieldKernels.exists_isPartnerKernel_isNormal_not_isNormal k h₂ h₃

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry DCAG.HProjective
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

/-- **Remark 4.19**, by `FieldKernels.exists_isPartnerKernel_not_hasPseudoRationalSingularities`. -/
theorem rem_not_normal (k : Type u) [Field k]
    [IsAlgClosed k] (h₂ : (2 : k) ≠ 0) (h₃ : (3 : k) ≠ 0) :
    ∃ (Y₁ Y₂ : Scheme.{u}) (f₁ : Y₁ ⟶ Spec (.of k)) (f₂ : Y₂ ⟶ Spec (.of k)) (_ : IsProper f₁)
      (_ : IsProper f₂) (_ : IsVariety k f₁) (E : DerivedCategory (pullback f₁ f₂).Modules)
      (hE : IsPartnerKernel f₁ f₂ E),
      AlgebraicGeometry.IsProjectiveMorphism f₁ ∧ topologicalKrullDim Y₁ = 2 ∧
      IsNormal Y₁ ∧ Scheme.IsLocalCompleteIntersectionOver k f₁ ∧ IsCohenMacaulay Y₁ ∧
      (hE.pointLocusFst : Set Y₁).Nonempty ∧ ¬ IsNormal Y₂ ∧
      ¬ Scheme.HasPseudoRationalSingularities k f₁ 2 :=
  DCAG.FieldKernels.exists_isPartnerKernel_not_hasPseudoRationalSingularities k h₂ h₃

end

end Lan26n
