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
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingSheafForms
import SchemeTheory.Varieties.BirationalForms
import SchemeTheory.Varieties.CanonicalForms
import SchemeTheory.Varieties.RegularForms
import SchemeTheory.Varieties.SmoothLocusOfNormal

/-!
# The comparator for [Lan26n]: regular and birational forms

The statements of `preprints/Full/Lan26n.lean` on regular and birational forms, proved from the
tagged theorems. This is a part of the solution module `Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

section

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))

/-- **Notation 4.1**, by `AlgebraicGeometry.Scheme.trdeg_functionField_eq`. -/
theorem not_differentials_transcendence_degree [IsIntegral Z] [LocallyOfFiniteType f] {d : ℕ}
    (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    Algebra.trdeg k Z.functionField = d :=
  AlgebraicGeometry.Scheme.trdeg_functionField_eq k f hd

/-- **Notation 4.1**, by `AlgebraicGeometry.Scheme.finrank_kaehlerDifferential_functionField`. -/
theorem not_differentials_dimensions [PerfectField k] [IsIntegral Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    Module.Finite Z.functionField Ω[Z.functionField⁄k] ∧
      Module.finrank Z.functionField Ω[Z.functionField⁄k] = d ∧
      Module.finrank Z.functionField (⋀[Z.functionField]^d Ω[Z.functionField⁄k]) = 1 :=
  AlgebraicGeometry.Scheme.finrank_kaehlerDifferential_functionField k f hd

end

/-- **Lemma 4.3**, by
    `AlgebraicGeometry.Scheme.free_exteriorPower_and_injective_of_isRegularLocalRing_stalk`. -/
theorem lem_regular_forms
    (k : Type u) [Field k] [PerfectField k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z)
    [IsRegularLocalRing (Z.presheaf.stalk z)] :
    letI := algebraStalkOfField k f z
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    haveI := isScalarTower_algebraStalkOfField k f z
    Module.Free (Z.presheaf.stalk z) (⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]) ∧
      Module.finrank (Z.presheaf.stalk z) (⋀[Z.presheaf.stalk z]^d Ω[Z.presheaf.stalk z⁄k]) = 1 ∧
      Function.Injective
        (KaehlerDifferential.mapExteriorPower k (Z.presheaf.stalk z) Z.functionField d) ∧
      ∀ (A : Type u) [CommRing A] [Algebra k A] [Algebra A Z.functionField]
        [IsScalarTower k A Z.functionField],
        Set.range (algebraMap A Z.functionField) =
          Set.range (algebraMap (Z.presheaf.stalk z) Z.functionField) →
        (KaehlerDifferential.integralForms k A Z.functionField d :
            Set (⋀[Z.functionField]^d Ω[Z.functionField⁄k])) =
          KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d :=
  AlgebraicGeometry.Scheme.free_exteriorPower_and_injective_of_isRegularLocalRing_stalk k f hd z

end

section

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential
open AlgebraicGeometry AlgebraicGeometry.Scheme

section

variable (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] (d : ℕ)

/-- **Lemma 4.5 (1)**, by
    `AlgebraicGeometry.Scheme.exists_genericSection_mem_canonicalForms_iff`. -/
theorem lem_canonical_sheaf1_stalks (k : Type u) [Field k] [PerfectField k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z] [LocallyOfFiniteType f]
    {d : ℕ} (hd : topologicalKrullDim Z = d) (z : Z) [IsRegularLocalRing (Z.presheaf.stalk z)] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI (z : Z) : Algebra k (Z.presheaf.stalk z) := algebraStalkOfField k f z
    haveI (z : Z) := isScalarTower_algebraStalkOfField k f z
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      (∃ U : Z.Opens, z ∈ U ∧ genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U)) ↔
        β ∈ KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d :=
  AlgebraicGeometry.Scheme.exists_genericSection_mem_canonicalForms_iff k f hd z

/-- **Lemma 4.5 (1)**, by
    `AlgebraicGeometry.Scheme.genericSection_mem_canonicalForms_iff_exists_formGerm_eq`. -/
theorem lem_canonical_sheaf1_image (k : Type u) [Field k]
    [PerfectField k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z]
    [LocallyOfFiniteType f] {d : ℕ} (hd : topologicalKrullDim Z = d) (U : Z.Opens) [Nonempty U]
    (hU : ∀ z ∈ U, IsRegularLocalRing (Z.presheaf.stalk z)) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∀ β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k],
      genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) ↔
        ∃ s : Γ(f.relativeDifferentialForms (d : ℤ), U), formGerm k f d U s = β :=
  AlgebraicGeometry.Scheme.genericSection_mem_canonicalForms_iff_exists_formGerm_eq k f hd U hU

end

end

section

open CategoryTheory AlgebraicGeometry

/-- **Lemma 4.5 (1), the points of codimension at most one**, by
    `AlgebraicGeometry.isRegularLocalRing_stalk_of_coheight_le_one`. -/
theorem lem_canonical_sheaf1_points_of_small_codimension {Z : Scheme.{u}}
    [IsLocallyNoetherian Z] [IsNormal Z] {z : Z} (hz : Order.coheight z ≤ 1) :
    IsRegularLocalRing (Z.presheaf.stalk z) :=
  AlgebraicGeometry.isRegularLocalRing_stalk_of_coheight_le_one hz

end

section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
  [IsProper f] {d : ℕ}

/-- **Lemma 4.5 (2)**, by `FieldKernels.exists_dualizingSheaf_hom_genericSheaf`. -/
theorem lem_canonical_sheaf2 [PerfectField k] [IsNormal Z]
    (hd : topologicalKrullDim Z = d) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∃ φ : dualizingSheaf f ⟶ genericSheaf Z (⋀[Z.functionField]^d Ω[Z.functionField⁄k]),
      ∀ U : Z.Opens, Function.Injective (φ.app U) ∧
        ∀ s, s ∈ Set.range (φ.app U) ↔ s ∈ (canonicalForms k f d).obj (op U) :=
  DCAG.FieldKernels.exists_dualizingSheaf_hom_genericSheaf f hd

/-- **Notation 4.6**, by `FieldKernels.dualizingSheafIsoCanonicalForms`. -/
theorem not_canonical_sheaf [PerfectField k] [IsNormal Z] (hd : topologicalKrullDim Z = d) :
    Nonempty (dualizingSheaf f ≅ genericSubsheaf (canonicalForms k f d)) :=
  ⟨DCAG.FieldKernels.dualizingSheafIsoCanonicalForms f hd⟩

/-- **Notation 4.6**, by `FieldKernels.injective_stalkSpecializes_dualizingSheaf`. -/
theorem not_canonical_sheaf_stalks [PerfectField k] [IsNormal Z]
    (hd : topologicalKrullDim Z = d) (z : Z) :
    Function.Injective
      ((dualizingSheaf f).presheaf.stalkSpecializes (genericPoint_specializes z)) :=
  DCAG.FieldKernels.injective_stalkSpecializes_dualizingSheaf f hd z

end

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z]
  [IsProper f] {d : ℕ}
variable {Z' : Scheme.{u}} [IsIntegral Z'] (g : Z' ⟶ Z) [IsProper g] [IsDominant g]

/-- **Notation 4.6**, by `FieldKernels.pushforwardDualizingSheafIso`. -/
theorem not_canonical_sheaf_pushforward_as_module [PerfectField k] [IsNormal Z'] (hg : IsBirational
    g)
    (hd : topologicalKrullDim Z = d) :
    Nonempty ((Scheme.Modules.pushforward g).obj (dualizingSheaf (g ≫ f)) ≅
      genericSubsheaf (pushforwardCanonicalForms k f g d)) :=
  ⟨DCAG.FieldKernels.pushforwardDualizingSheafIso f g hg hd⟩

end

end

section

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential
open AlgebraicGeometry AlgebraicGeometry.Scheme

section

variable (k : Type u) [Field k] {Z Z' : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (g : Z' ⟶ Z)
variable [IsIntegral Z] [IsIntegral Z']
variable (d : ℕ)

/-- **Lemma 4.7 (1)**, by `AlgebraicGeometry.Scheme.exists_range_algebraMap_stalk_eq`. -/
theorem lem_pushforward1 [IsNormal Z] [IsLocallyNoetherian Z] [IsProper g]
    [IsDominant g] (hg : IsBirational g) (z : Z) (hz : Order.coheight z = 1) :
    ∃ y : Z', Order.coheight y = 1 ∧ g y = z ∧
      (algebraMap (Z'.presheaf.stalk y) Z'.functionField).range =
        (g.functionFieldMap.hom.comp (algebraMap (Z.presheaf.stalk z) Z.functionField)).range :=
  AlgebraicGeometry.Scheme.exists_range_algebraMap_stalk_eq g hg z hz

/-- **Lemma 4.7 (2)**, by `AlgebraicGeometry.Scheme.pushforwardCanonicalForms_le`. -/
theorem lem_pushforward2 [IsNormal Z] [LocallyOfFiniteType f] [IsProper g]
    [IsDominant g] (hg : IsBirational g) :
    ∀ U, (pushforwardCanonicalForms k f g d).obj U ≤ (canonicalForms k f d).obj U :=
  AlgebraicGeometry.Scheme.pushforwardCanonicalForms_le k f g d hg

/-- **Lemma 4.7 (3)**, by `AlgebraicGeometry.Scheme.pushforwardCanonicalForms_eq_iff`. -/
theorem lem_pushforward3 [IsNormal Z] [LocallyOfFiniteType f] [IsProper g]
    [IsDominant g] (hg : IsBirational g) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    letI (y : Z') : Algebra k (Z'.presheaf.stalk y) := algebraStalkOfField k (g ≫ f) y
    haveI (y : Z') := isScalarTower_algebraStalkOfField k (g ≫ f) y
    pushforwardCanonicalForms k f g d = canonicalForms k f d ↔
      ∀ y : Z', Order.coheight y = 1 →
        ∀ (U : Z.Opens) (β : ⋀[Z.functionField]^d Ω[Z.functionField⁄k]),
        g y ∈ U → genericSection Z _ U β ∈ (canonicalForms k f d).obj (op U) →
          pullbackForms k f g d β ∈
            KaehlerDifferential.integralForms k (Z'.presheaf.stalk y) Z'.functionField d :=
  AlgebraicGeometry.Scheme.pushforwardCanonicalForms_eq_iff k f g d hg

end

end

end Lan26n
