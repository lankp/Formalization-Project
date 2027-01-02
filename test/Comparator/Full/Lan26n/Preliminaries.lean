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
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedPullbackSupport
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedSupportSplitting
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.SkyscraperCriterion
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition

/-!
# The comparator for [Lan26n]: dualizing complexes, supports and skyscraper sheaves

The statements of `preprints/Full/Lan26n.lean` on dualizing complexes, supports and skyscraper
sheaves, proved from the tagged theorems. This is a part of the solution module
`Comparator.Full.Lan26n`.

## References

* [Lan26n] P. Lank, *Arithmetic toricness is a Fourier–Mukai invariant*.
-/

namespace Lan26n

universe u

section

open AlgebraicGeometry CategoryTheory DCAG.Duality TopologicalSpace
attribute [local instance] HasDerivedCategory.standard
open DCAG.FieldKernels

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]

/-- **Lemma 2.1 (1, first claim)**, by
    `FieldKernels.isNormalizedDualizingComplex_derivedStalk_dualizingComplex`. -/
theorem lem_dualizing1_first_claim [IsLocallyNoetherian Z] {z : Z}
    (hz : IsClosed ({z} : Set Z)) :
    Dualizing.IsNormalizedDualizingComplex.{u, u}
      ((derivedStalkFunctor z).obj (dualizingComplex f)) :=
  DCAG.FieldKernels.isNormalizedDualizingComplex_derivedStalk_dualizingComplex f hz

end

section

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
  [IsSeparated f] [LocallyOfFiniteType f] [QuasiCompact f]
variable [IsLocallyNoetherian Z]

/-- **Lemma 2.1 (1, second claim)**, by
    `FieldKernels.isGorensteinLocalRing_stalk_iff_exists_iso_shift`. -/
theorem lem_dualizing1_second_claim (z : Z) :
    Dualizing.IsGorensteinLocalRing (Z.presheaf.stalk z) ↔
      ∃ n : ℤ, Nonempty ((derivedStalkFunctor z).obj (dualizingComplex f) ≅
        ((DerivedCategory.singleFunctor _ 0).obj
          (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z)))⟦n⟧) :=
  DCAG.FieldKernels.isGorensteinLocalRing_stalk_iff_exists_iso_shift f z

/-- **Lemma 2.1 (1, last claim)**, by `FieldKernels.ringKrullDim_stalk_eq_of_iso_shift`. -/
theorem lem_dualizing1_last_claim {z : Z} (hz : IsClosed ({z} : Set Z)) {n : ℤ}
    (e : (derivedStalkFunctor z).obj (dualizingComplex f) ≅
      ((DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of (Z.presheaf.stalk z) (Z.presheaf.stalk z)))⟦n⟧) :
    ∃ d : ℕ, ringKrullDim (Z.presheaf.stalk z) = d ∧ n = d :=
  DCAG.FieldKernels.ringKrullDim_stalk_eq_of_iso_shift f hz e

/-- **Lemma 2.1 (2)**, by `FieldKernels.exists_isInvertible_derivedPullback_dualizingSheaf_iso`. -/
theorem lem_dualizing2 [IsIntegral Z] :
    ∃ L : (fieldGorensteinLocus f).toScheme.Modules,
      DCAG.SheafOfModules.IsInvertible (fieldGorensteinLocus f).toScheme.presheaf
        (fieldGorensteinLocus f).toScheme.ringCatSheaf.2 L ∧
      Nonempty ((Scheme.Modules.derivedPullback (fieldGorensteinLocus f).ι).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f)) ≅
        (DerivedCategory.singleFunctor _ 0).obj L) ∧
      Nonempty ((Scheme.Modules.derivedPullback (fieldGorensteinLocus f).ι).obj
          (dualizingComplex f) ≅
        ((Scheme.Modules.derivedPullback (fieldGorensteinLocus f).ι).obj
          ((DerivedCategory.singleFunctor Z.Modules 0).obj
            (dualizingSheaf f)))⟦(natDim Z : ℤ)⟧) :=
  DCAG.FieldKernels.exists_isInvertible_derivedPullback_dualizingSheaf_iso f

/-- **Lemma 2.1 (3, first claim)**, by
    `FieldKernels.nonempty_dualizingComplex_iso_dualizingSheaf_shift`. -/
theorem lem_dualizing3_first_claim
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) :
    Nonempty (dualizingComplex f ≅
      ((DerivedCategory.singleFunctor Z.Modules 0).obj (dualizingSheaf f))⟦(natDim Z : ℤ)⟧) :=
  DCAG.FieldKernels.nonempty_dualizingComplex_iso_dualizingSheaf_shift f hZ hd

/-- **Lemma 2.1 (3, second claim)**, by
    `FieldKernels.isNormalizedDualizingComplex_stalk_dualizingSheaf_shift`. -/
theorem lem_dualizing3_second_claim
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) (z : Z) {n : ℕ}
    (hn : ringKrullDim (Z.presheaf.stalk z) = n) :
    Dualizing.IsNormalizedDualizingComplex.{u, u}
      (((DerivedCategory.singleFunctor _ 0).obj
        ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z z).obj (dualizingSheaf f)))⟦(n : ℤ)⟧) :=
  DCAG.FieldKernels.isNormalizedDualizingComplex_stalk_dualizingSheaf_shift f hZ hd z hn

/-- **Lemma 2.1 (3, last claim)**, by `FieldKernels.finrank_stalk_dualizingSheaf_eq_one`. -/
theorem lem_dualizing3_last_claim
    (hZ : AlgebraicGeometry.IsCohenMacaulay Z) (hd : Equidimensional Z) {z : Z}
    (hz : IsField (Z.presheaf.stalk z)) :
    Module.finrank (Z.presheaf.stalk z)
      ((DCAG.ModuleSkyscraper.modulesStalkFunctor Z z).obj (dualizingSheaf f)) = 1 :=
  DCAG.FieldKernels.finrank_stalk_dualizingSheaf_eq_one f hZ hd hz

end

end

section

open CategoryTheory
attribute [local instance 10000] HasDerivedCategory.standard
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

section

variable {X Y : Scheme.{u}}

/-- **Lemma 2.2 (1)**, by
    `AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived`. -/
theorem lem_supports1 [IsNoetherian X] [IsNoetherian Y]
    (g : Y ⟶ X) {E : DerivedCategory X.Modules} (hE : boundedCoherentDerived X E) :
    derivedSupp ((Scheme.Modules.derivedPullback g).obj E) = g ⁻¹' derivedSupp E :=
  AlgebraicGeometry.Scheme.Modules.derivedSupp_derivedPullback_of_boundedCoherentDerived g hE

end

end

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
    AlgebraicGeometry.Scheme.Modules
attribute [local instance] HasDerivedCategory.standard
universe w

section

variable {X : Scheme.{u}}

/-- **Lemma 2.2 (2)**, by
    `AlgebraicGeometry.Scheme.Modules.exists_iso_biprod_of_derivedSupp_eq_union`. -/
theorem lem_supports2 {E : DerivedCategory X.Modules}
    (hE : boundedCoherentDerived X E) {S T : Set X} (hS : IsClosed S) (hT : IsClosed T)
    (hS0 : S.Nonempty) (hT0 : T.Nonempty) (hST : Disjoint S T) (h : derivedSupp E = S ∪ T) :
    ∃ E₁ E₂ : DerivedCategory X.Modules, ¬ IsZero E₁ ∧ ¬ IsZero E₂ ∧ Nonempty (E ≅ E₁ ⊞ E₂) :=
  AlgebraicGeometry.Scheme.Modules.exists_iso_biprod_of_derivedSupp_eq_union hE hS hT hS0 hT0 hST h

/-- **Lemma 2.2 (3)**, by `AlgebraicGeometry.Scheme.Modules.isConnected_derivedSupp`. -/
theorem lem_supports3 {E : DerivedCategory X.Modules}
    (hE : boundedCoherentDerived X E) (hE0 : ¬ IsZero E)
    (hid : ∀ p : End E, IsIdempotentElem p → p = 0 ∨ p = 1) :
    _root_.IsConnected (derivedSupp E) :=
  AlgebraicGeometry.Scheme.Modules.isConnected_derivedSupp hE hE0 hid

end

end

section

open CategoryTheory CategoryTheory.Limits
open DCAG.CompleteIntersection (skyscraperObj)
open AlgebraicGeometry AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules
attribute [local instance] HasDerivedCategory.standard

section

variable {X : Scheme.{u}}

/-- **Lemma 2.3**, by `AlgebraicGeometry.Scheme.Modules.exists_iso_skyscraperObj_shift`. -/
theorem lem_skyscraper [IsNoetherian X] (E : DerivedCategory X.Modules)
    (hE : boundedCoherentDerived X E) (hE0 : ¬ IsZero E) (hfin : (derivedSupp E).Finite)
    (hcl : ∀ x ∈ derivedSupp E, IsClosed ({x} : Set X))
    (hneg : ∀ i : ℤ, i < 0 → ∀ g : E ⟶ E⟦i⟧, g = 0) (hEnd : IsField (End E)) :
    ∃ x : X, IsClosed ({x} : Set X) ∧ ∃ m : ℤ, Nonempty (E ≅ (skyscraperObj X x)⟦m⟧) :=
  AlgebraicGeometry.Scheme.Modules.exists_iso_skyscraperObj_shift E hE hE0 hfin hcl hneg hEnd

end

end

end Lan26n
