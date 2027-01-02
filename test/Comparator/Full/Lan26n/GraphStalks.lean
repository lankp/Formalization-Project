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
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.GraphStalk.Basic
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.FieldKernels.PartnerGraph

/-!
# The comparator for [Lan26n]: the stalks of a kernel along a graph

The statements of `preprints/Full/Lan26n.lean` on the stalks of a kernel along a graph, proved from
the tagged theorems. This is a part of the solution module
`Comparator.Full.Lan26n`.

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

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}

/-- **Lemma 4.11**, by `FieldKernels.IsPartnerKernel.nonempty_iso_dualizingSheaf_shift`. -/
theorem lem_partner1_partner [AlgebraicGeometry.IsIntegral Y₁]
    (hE : IsPartnerKernel f₁ f₂ E) (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) {d : ℕ}
    (hd : topologicalKrullDim Y₁ = d) :
    ConnectedSpace Y₂ ∧ AlgebraicGeometry.IsCohenMacaulay Y₂ ∧ Equidimensional Y₂ ∧
      topologicalKrullDim Y₂ = d ∧
      Nonempty (dualizingComplex f₁ ≅
        ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))⟦(d : ℤ)⟧) ∧
      Nonempty (dualizingComplex f₂ ≅
        ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂))⟦(d : ℤ)⟧) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_iso_dualizingSheaf_shift hE h₁ hd

/-- **Lemma 4.11**, by
    `FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingSheaf`. -/
theorem lem_partner1_category_of_twists (hE : IsPartnerKernel f₁ f₂ E) :
    boundedCoherentDerived (pullback f₁ f₂)
        (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
          ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
            ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁)))) ∧
      boundedCoherentDerived (pullback f₁ f₂)
        (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
          ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
            ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) :=
  DCAG.FieldKernels.IsPartnerKernel.boundedCoherentDerived_tensor_dualizingSheaf hE

/-- **Lemma 4.11**, by `FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingSheaf_iso`. -/
theorem lem_partner1_twists (hE : IsPartnerKernel f₁ f₂ E)
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd : Equidimensional Y₁) :
    Nonempty (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) :=
  DCAG.FieldKernels.IsPartnerKernel.nonempty_tensor_dualizingSheaf_iso hE h₁ hd

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace
    AlgebraicGeometry.Scheme.Modules DCAG.DerivedTensor.RingedSite DCAG.ModuleSkyscraper
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
variable {U : Scheme.{u}} [IsIntegral U] {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

omit [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂] in
/-- **Lemma 4.11**, by `FieldKernels.graph_genericPoint`. -/
theorem lem_partner2 [AlgebraicGeometry.IsIntegral Y₁] (i : U ⟶ Y₁) (φ : U ⟶ Y₂)
    [IsOpenImmersion i] [IsOpenImmersion φ] (s : LocallyConstant U ℤ) :
    (∀ z, s z = s (genericPoint U)) ∧ i (genericPoint U) = genericPoint Y₁ ∧
      closure {φ (genericPoint U)} = closure (Set.range φ) ∧
      closure {φ (genericPoint U)} ∈ irreducibleComponents Y₂ ∧
      IsIso (i.stalkMap (genericPoint U)) ∧ IsIso (φ.stalkMap (genericPoint U)) :=
  DCAG.FieldKernels.graph_genericPoint i φ s

end

end

section

open AlgebraicGeometry CategoryTheory Limits
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)
variable [IsOpenImmersion i] [IsOpenImmersion φ] (u : U)

omit [IsOpenImmersion φ] in
/-- **Lemma 4.11**, by `FieldKernels.bijective_residue_comp_stalkMap_fst`. -/
theorem lem_partner3_first_residue_field_map (hu : IsField (U.presheaf.stalk u)) :
    Function.Bijective ((IsLocalRing.residue ((pullback f₁ f₂).presheaf.stalk (graphMap w u))).comp
      ((pullback.fst f₁ f₂).stalkMap (graphMap w u)).hom) :=
  DCAG.FieldKernels.bijective_residue_comp_stalkMap_fst w u hu

/-- **Lemma 4.11**, by `FieldKernels.residue_stalkMap_snd_eq`. -/
theorem lem_partner3_compatibility (hu : IsField (U.presheaf.stalk u)) (c) :
    IsLocalRing.residue _ (((pullback.snd f₁ f₂).stalkMap (graphMap w u)).hom
        ((graphStalkEquivSnd w u).symm (graphStalkEquivFst w u c))) =
      IsLocalRing.residue _ (((pullback.fst f₁ f₂).stalkMap (graphMap w u)).hom c) :=
  DCAG.FieldKernels.residue_stalkMap_snd_eq w u hu c

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace
    AlgebraicGeometry.Scheme.Modules DCAG.DerivedTensor.RingedSite DCAG.ModuleSkyscraper
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
variable {U : Scheme.{u}} [IsIntegral U] {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

omit [AlgebraicGeometry.IsProper f₁] [IsOpenImmersion φ] in
/-- **Lemma 4.11**, by `FieldKernels.nonempty_derivedStalk_genericPoint_iso`. -/
theorem lem_partner3_stalk_of_kernel
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) :
    Nonempty ((derivedStalkFunctor (graphMap w (genericPoint U))).obj E ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of ((pullback f₁ f₂).presheaf.stalk (graphMap w (genericPoint U)))
          (IsLocalRing.ResidueField ((pullback f₁ f₂).presheaf.stalk
            (graphMap w (genericPoint U))))))⟦s (genericPoint U)⟧) :=
  DCAG.FieldKernels.nonempty_derivedStalk_genericPoint_iso w hL e

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.FieldKernels

section

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)

/-- **Lemma 4.11**, by `FieldKernels.fst_graphMap_apply`. -/
theorem lem_partner3_first_projection (u : U) : pullback.fst f₁ f₂ (graphMap w u) = i u :=
  DCAG.FieldKernels.fst_graphMap_apply w u

end

end

section

open AlgebraicGeometry CategoryTheory Limits
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)
variable [IsOpenImmersion i] [IsOpenImmersion φ] (u : U)

/-- **Lemma 4.11**, by `FieldKernels.bijective_residue_comp_stalkMap_snd`. -/
theorem lem_partner3_second_residue_field_map (hu : IsField (U.presheaf.stalk u)) :
    Function.Bijective ((IsLocalRing.residue ((pullback f₁ f₂).presheaf.stalk (graphMap w u))).comp
      ((pullback.snd f₁ f₂).stalkMap (graphMap w u)).hom) :=
  DCAG.FieldKernels.bijective_residue_comp_stalkMap_snd w u hu

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.FieldKernels

section

variable {S U Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} {i : U ⟶ Y₁} {φ : U ⟶ Y₂}
  (w : φ ≫ f₂ = i ≫ f₁)

/-- **Lemma 4.11**, by `FieldKernels.snd_graphMap_apply`. -/
theorem lem_partner3_second_projection (u : U) : pullback.snd f₁ f₂ (graphMap w u) = φ u :=
  DCAG.FieldKernels.snd_graphMap_apply w u

end

end

section

open AlgebraicGeometry CategoryTheory Limits DCAG.Duality TopologicalSpace
    AlgebraicGeometry.Scheme.Modules DCAG.DerivedTensor.RingedSite DCAG.ModuleSkyscraper
attribute [local instance 10000] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ Spec (.of k)}
  {f₂ : Y₂ ⟶ Spec (.of k)} [AlgebraicGeometry.IsProper f₁] [AlgebraicGeometry.IsProper f₂]
  {E : DerivedCategory (pullback f₁ f₂).Modules}
variable {U : Scheme.{u}} [IsIntegral U] {i : U ⟶ Y₁} {φ : U ⟶ Y₂} [IsOpenImmersion i]
  [IsOpenImmersion φ] (w : φ ≫ f₂ = i ≫ f₁) {L : U.Modules} {s : LocallyConstant U ℤ}

omit [AlgebraicGeometry.IsProper f₂] [IsOpenImmersion φ] in
/-- **Lemma 4.11**, by `FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_fst`. -/
theorem lem_partner4_dimension_for_first_factor
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁) :
    Nonempty (Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))
      ≃ₗ[Y₁.presheaf.stalk (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))]
        (modulesStalkFunctor Y₁ (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₁)) :=
  DCAG.FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_fst w h₁ hd₁

/-- **Lemma 4.11**, by `FieldKernels.bijective_tensorStalkProduct_dualizingSheaf`. -/
theorem lem_partner4_tensor_products
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) :
    Function.Bijective ((pullback.fst f₁ f₂).tensorStalkProduct (graphMap w (genericPoint U)) E
        (dualizingSheaf f₁) (-s (genericPoint U))) ∧
      Function.Bijective ((pullback.snd f₁ f₂).tensorStalkProduct (graphMap w (genericPoint U)) E
        (dualizingSheaf f₂) (-s (genericPoint U))) :=
  DCAG.FieldKernels.bijective_tensorStalkProduct_dualizingSheaf w h₁ hd₁ h₂ hd₂ hL e

/-- **Lemma 4.11**, by `FieldKernels.existsUnique_addEquiv_stalk_dualizingSheaf`. -/
theorem lem_partner4_comparison
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s))
    (θ : ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁))) ≅
      ((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
        ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
          ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))) :
    ∃! ψ : (modulesStalkFunctor Y₁ (pullback.fst f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₁) ≃+
        (modulesStalkFunctor Y₂ (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₂),
      (∀ c x, ψ (c • x) = (graphStalkEquivSnd w (genericPoint U)).symm
        (graphStalkEquivFst w (genericPoint U) c) • ψ x) ∧
      ∀ a x, (DerivedCategory.homologyFunctor _ (-s (genericPoint U) + 0)).map
          ((derivedStalkFunctor (graphMap w (genericPoint U))).map θ.hom)
            ((pullback.fst f₁ f₂).stalkProduct (graphMap w (genericPoint U)) E
              (dualizingSheaf f₁) (-s (genericPoint U)) a x) =
        (pullback.snd f₁ f₂).stalkProduct (graphMap w (genericPoint U)) E
          (dualizingSheaf f₂) (-s (genericPoint U)) a (ψ x) :=
  DCAG.FieldKernels.existsUnique_addEquiv_stalk_dualizingSheaf w h₁ hd₁ h₂ hd₂ hL e θ

/-- **Lemma 4.11**, by `FieldKernels.isZero_homology_stalk_tensor_dualizingSheaf`. -/
theorem lem_partner4_degrees
    (h₁ : AlgebraicGeometry.IsCohenMacaulay Y₁) (hd₁ : Equidimensional Y₁)
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂)
    (hL : DCAG.SheafOfModules.IsInvertible U.presheaf U.ringCatSheaf.property L)
    (e : (Scheme.Modules.derivedPullback (baseChangeInclusion f₁ f₂ i)).obj E ≅
      (Scheme.Modules.derivedPushforward (φ.graphSection f₂ w)).obj (locallyConstantShift L s)) {n :
        ℤ}
    (hn : n ≠ -s (genericPoint U)) :
    IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((derivedStalkFunctor (graphMap w (genericPoint U))).obj
          (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
            ((Scheme.Modules.derivedPullback (pullback.fst f₁ f₂)).obj
              ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₁)))))) ∧
      IsZero ((DerivedCategory.homologyFunctor _ n).obj
        ((derivedStalkFunctor (graphMap w (genericPoint U))).obj
          (((derivedTensorProductFunctor (pullback f₁ f₂).toRingedSpace.sheaf).obj E).obj
            ((Scheme.Modules.derivedPullback (pullback.snd f₁ f₂)).obj
              ((DerivedCategory.singleFunctor _ 0).obj (dualizingSheaf f₂)))))) :=
  DCAG.FieldKernels.isZero_homology_stalk_tensor_dualizingSheaf w h₁ hd₁ h₂ hd₂ hL e hn

omit [AlgebraicGeometry.IsProper f₁] [IsOpenImmersion i] in
/-- **Lemma 4.11**, by `FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_snd`. -/
theorem lem_partner4_dimension_for_second_factor
    (h₂ : AlgebraicGeometry.IsCohenMacaulay Y₂) (hd₂ : Equidimensional Y₂) :
    Nonempty (Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))
      ≃ₗ[Y₂.presheaf.stalk (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))]
        (modulesStalkFunctor Y₂ (pullback.snd f₁ f₂ (graphMap w (genericPoint U)))).obj
          (dualizingSheaf f₂)) :=
  DCAG.FieldKernels.nonempty_stalk_dualizingSheaf_graphMap_snd w h₂ hd₂

end

end

end Lan26n
