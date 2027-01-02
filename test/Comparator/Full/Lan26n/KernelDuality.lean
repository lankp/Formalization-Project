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
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.CurvesThroughPoint
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.DegreeOnFibres
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GorensteinPoints
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.KernelDuality

/-!
# The comparator for [Lan26n]: duality for kernels, Gorenstein points and degrees

The statements of `preprints/Full/Lan26n.lean` on duality for kernels, Gorenstein points and
degrees, proved from the tagged theorems. This is a part of the solution module
`Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.DerivedTensor.RingedSite (derivedTensorProductFunctor)
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels
attribute [local instance 10000]
  DCAG.Topology.hasSheafify_opens
  AlgebraicGeometry.RingedSite.moduleWEqualsLocallyBijective
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.sheafTensor_additive
  AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.sheafTensor_obj_additive

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [IsProper f₁] [IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Lemma 3.16**, by
    `FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_fst`. -/
theorem lem_duality_first_object :
    boundedCoherentDerived _
      (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₁))) :=
  DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_fst hE

/-- **Lemma 3.16**, by `FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingComplex_iso`. -/
theorem lem_duality_isomorphism :
    Nonempty (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.fst f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₁)) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₂))) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingComplex_iso hE

/-- **Lemma 3.16**, by
    `FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_snd`. -/
theorem lem_duality_second_object :
    boundedCoherentDerived _
      (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((derivedPullback (pullback.snd f₁ f₂).toLRSHom.toShHom).obj (dualizingComplex f₂))) :=
  DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingComplex_snd hE

end

end

section

open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {v : ↥(pullback f₁ f₂)} (hv : v ∈ derivedSupp E)
include hE hv

/-- **Corollary 3.17 (first claim)**, by
    `FieldKernels.IsPartnerKernel.isGorensteinLocalRing_iff_of_mem_derivedSupp`. -/
theorem cor_gorenstein_first_claim :
    have := isNoetherian_of_locallyOfFiniteType f₁
    have := isNoetherian_of_locallyOfFiniteType f₂
    Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v)) ↔
      Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk (pullback.snd f₁ f₂ v)) :=
  DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_iff_of_mem_derivedSupp hE hv

/-- **Corollary 3.17 (last claim)**, by
    `FieldKernels.IsPartnerKernel.ringKrullDim_stalk_eq_of_mem_derivedSupp`. -/
theorem cor_gorenstein_last_claim (hvc : IsClosed ({v} : Set ↥(pullback f₁ f₂)))
    (hG : have := isNoetherian_of_locallyOfFiniteType f₁
      Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v))) :
    ringKrullDim (Y₁.presheaf.stalk (pullback.fst f₁ f₂ v)) =
      ringKrullDim (Y₂.presheaf.stalk (pullback.snd f₁ f₂ v)) :=
  DCAG.FieldKernels.IsPartnerKernel.ringKrullDim_stalk_eq_of_mem_derivedSupp hE hv hvc hG

end

end

section

open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels

/-- **Notation 3.18**, by
    `FieldKernels.exists_isInvertible_dualizingSheaf_iso_of_isGorenstein`. -/
theorem notation_3_18_dualizing_sheaf_on_curve {k : Type u} [Field k]
    {Z C : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsSeparated f] [LocallyOfFiniteType f]
    [QuasiCompact f] [IsLocallyNoetherian Z] [IsIntegral Z] (i : C ⟶ Z)
    (hC : ∀ c, Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk (i c))) :
    ∃ N : C.Modules, DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N ∧
      Nonempty ((Scheme.Modules.derivedPullback i).obj
        ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f)) ≅
        (DerivedCategory.singleFunctor C.Modules 0).obj N) :=
  DCAG.FieldKernels.exists_isInvertible_dualizingSheaf_iso_of_isGorenstein f i hC

end

section

open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {y' : Y₂} (hy' : IsClosed ({y'} : Set Y₂))
  (hG : have := isNoetherian_of_locallyOfFiniteType f₂
    Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk y'))
include hE hG

/-- **Lemma 3.19 (first claim)**, by
    `FieldKernels.IsPartnerKernel.isGorensteinLocalRing_stalk_of_mem_fibre`. -/
theorem lem_degree_first_claim {y : Y₁}
    (hy : fibreInclusionSnd f₁ f₂ hy' y ∈ derivedSupp E) :
    have := isNoetherian_of_locallyOfFiniteType f₁
    Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk y) :=
  DCAG.FieldKernels.IsPartnerKernel.isGorensteinLocalRing_stalk_of_mem_fibre hE hy' hG hy

end

section

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
  {y' : Y₂} (hy' : IsClosed ({y'} : Set Y₂))
  (hG : have := isNoetherian_of_locallyOfFiniteType f₂
    Dualizing.IsGorensteinLocalRing (Y₂.presheaf.stalk y'))
variable {C : Scheme.{u}} (i : C ⟶ Y₁)

include hE hG in
/-- **Lemma 3.19 (last claim)**, by
    `FieldKernels.IsPartnerKernel.invertibleCurveDegree_dualizingSheaf_eq_zero`. -/
theorem lem_degree_last_claim [IsIntegral Y₁] [IsClosedImmersion i]
    [IsCurve k (i ≫ f₁)] (hC : ∀ c, fibreInclusionSnd f₁ f₂ hy' (i c) ∈ derivedSupp E)
    (N : C.Modules)
    [DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N]
    (e : (Scheme.Modules.derivedPullback i).obj
      ((DerivedCategory.singleFunctor Y₁.Modules 0).obj (dualizingSheaf f₁)) ≅
      (DerivedCategory.singleFunctor C.Modules 0).obj N) :
    invertibleCurveDegree k (i ≫ f₁)
      (IsCurve.topologicalKrullDim_eq_one (k := k) (f := i ≫ f₁)).le N = 0 :=
  DCAG.FieldKernels.IsPartnerKernel.invertibleCurveDegree_dualizingSheaf_eq_zero hE hy' hG i
    hC N e

end

end

section

open AlgebraicGeometry CategoryTheory Limits AlgebraicGeometry.Scheme.Modules
attribute [local instance 100000] HasDerivedCategory.standard
open DCAG.FieldKernels DCAG.FieldKernels.IsPartnerKernel

section

variable {k : Type u} [Field k] [IsAlgClosed k]
  {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)} {f₂ : Y₂ ⟶ Spec (.of k)}
  [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules} (hE : IsPartnerKernel f₁ f₂ E)
include hE

/-- **Proposition 3.20**, by
    `FieldKernels.IsPartnerKernel.mem_pointLocusFst_of_forall_degree_ne_zero`. -/
theorem prop_curves [IsIntegral Y₁] {y : Y₁}
    (hy : IsClosed ({y} : Set Y₁)) (hG : have := isNoetherian_of_locallyOfFiniteType f₁
      Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk y))
    (h : have := isNoetherian_of_locallyOfFiniteType f₁
      ∀ (C : Scheme.{u}) (i : C ⟶ Y₁) [IsClosedImmersion i] [IsCurve k (i ≫ f₁)],
      y ∈ Set.range i → (∀ c, Dualizing.IsGorensteinLocalRing (Y₁.presheaf.stalk (i c))) →
      ∀ (N : C.Modules)
        [DCAG.SheafOfModules.IsInvertible C.presheaf C.ringCatSheaf.2 N],
      Nonempty ((Scheme.Modules.derivedPullback i).obj
          ((DerivedCategory.singleFunctor Y₁.Modules 0).obj (dualizingSheaf f₁)) ≅
        (DerivedCategory.singleFunctor C.Modules 0).obj N) →
      invertibleCurveDegree k (i ≫ f₁)
        (IsCurve.topologicalKrullDim_eq_one (k := k) (f := i ≫ f₁)).le N ≠ 0) :
    y ∈ hE.pointLocusFst :=
  DCAG.FieldKernels.IsPartnerKernel.mem_pointLocusFst_of_forall_degree_ne_zero hE hy hG h

end

end

end Lan26n
