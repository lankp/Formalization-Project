/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Supported.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldSpaceRingHom.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicChain.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Limits.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ZariskiSite.Defs
import Preliminaries.Categories.ObjectProperty.RetractDense.Defs
import Preliminaries.Fields.KummerExtension.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CrepantDivisor.Defs
import SchemeTheory.Divisors.DivisorFunctions.Defs
import SchemeTheory.Divisors.DivisorIdeal.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Hurwitz.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Defs
import SchemeTheory.Divisors.Ramification.Defs
import SchemeTheory.Divisors.RatAmple.Defs
import SchemeTheory.Divisors.RatCartier.Defs
import SchemeTheory.Divisors.RatCartier.Pullback.Defs
import SchemeTheory.Divisors.RatLinearEquivalence.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Pullback.Defs
import SchemeTheory.Divisors.RegularPullback.Defs
import SchemeTheory.Divisors.RelativelyBig.Defs
import SchemeTheory.Divisors.RelativelyNef.Defs
import SchemeTheory.Divisors.StrictNormalCrossings.Defs
import SchemeTheory.Divisors.WeilDivisor.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FieldTrace.Defs
import SchemeTheory.MorphismsOfSchemes.KummerCover.Defs
import SchemeTheory.MorphismsOfSchemes.Birational.LogResolution.Defs
import SchemeTheory.Divisors.BirationalTransform.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.NormalModel.Discrepancy.Defs
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Defs
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Modules.ModulesLinearOver.Defs
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import AlgebraicSpaceTheory.ToricSpaces.Defs
import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor
import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
import SchemeTheory.Divisors.ReesAlgebra.BlowUp
import SchemeTheory.Divisors.EffectiveCartierAffineLocal
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekComposition
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.FiniteTwistedInverseImage
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekEtale
import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
import SchemeTheory.Divisors.Containing
import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.Birational.Stability
import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic
import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportTriangulated
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackCompositionPullbackData
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTopDegree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedSingleCounit
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.InfinitesimalNeighbourhoodImmersion
import SchemeTheory.Varieties.NumericalIntersection
import Preliminaries.DerivedCategories.Quotient
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.MoreOnAlgebra.Dualizing.Complex
import Preliminaries.MoreOnAlgebra.Excellent.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.OfHenselization
import Preliminaries.CommutativeAlgebra.KrullDimension.SystemOfParameters.Regular
import Preliminaries.MoreOnAlgebra.RegularRingHom
import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.LocalRing
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Restrict
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.StrictNormalCrossings
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Crepant
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.LogResolution
import SchemeTheory.MorphismsOfSchemes.Birational.LocalRing

/-!
# The solution of the third-tier comparator for [Lan26m]: discrepancies

The statements of `preprints/Full/Lan26m.lean` on discrepancies (Lemma 9.13),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe w u

/-! ### Section 9: discrepancies -/

section Discrepancies

open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {W Y Y' Y₁ Y₂ : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  [IsNoetherian Y'] [IsNormal Y'] [IsNoetherian Y₁] [IsNormal Y₁] [IsNoetherian Y₂] [IsNormal Y₂]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- **Lemma 9.13 (1)**, by `AlgebraicGeometry.discrepancy_comp_strictTransform`. -/
theorem lem_vanishing_discrepancies_model_strict_transforms (g : Y' ⟶ Y) (h : Y ⟶ W) [IsProper g]
    [IsProper h] (hg : IsBirational g) (hh : IsBirational h) (hgh : IsBirational (g ≫ h))
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} (hy : coheight y = 1) :
    discrepancy (g ≫ h) hgh hω s hΔ (strictTransform g hg hy) = discrepancy h hh hω s hΔ y :=
  discrepancy_comp_strictTransform g h hg hh hω s hΔ hy

/-- **Lemma 9.13 (1)**, by `AlgebraicGeometry.discrepancy_eq_of_localRing_eq`. -/
theorem lem_vanishing_discrepancies_model_local_rings (hW : IsExcellentScheme W) (h₁ : Y₁ ⟶ W)
    (h₂ : Y₂ ⟶ W) [IsProper h₁] [IsProper h₂] (hh₁ : IsBirational h₁) (hh₂ : IsBirational h₂)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y₁ : Y₁} {y₂ : Y₂} (hy₁ : coheight y₁ = 1)
    (hy₂ : coheight y₂ = 1) (hy : h₁ y₁ = h₂ y₂) {η : W}
    (hη₁ : h₁ (Y₁.componentGenericPoint y₁) = η) (hη₂ : h₂ (Y₂.componentGenericPoint y₂) = η)
    (hR : ∀ f : W.presheaf.stalk η,
      (∃ a, Y₁.presheaf.stalkSpecializes (Y₁.componentGenericPoint_specializes y₁) a =
        h₁.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη₁) f)) ↔
      ∃ a, Y₂.presheaf.stalkSpecializes (Y₂.componentGenericPoint_specializes y₂) a =
        h₂.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη₂) f)) :
    discrepancy h₁ hh₁ hω s hΔ y₁ = discrepancy h₂ hh₂ hω s hΔ y₂ :=
  discrepancy_eq_of_localRing_eq hW h₁ h₂ hh₁ hh₂ hω s hΔ hy₁ hy₂ hy hη₁ hη₂ (Subring.ext hR)

omit [AlgebraicGeometry.IsNoetherian W] [AlgebraicGeometry.IsNoetherian Y₁]
  [AlgebraicGeometry.IsNoetherian Y₂] in
/-- **Lemma 9.13 (1)**, by `AlgebraicGeometry.apply_eq_of_localRing_eq`. -/
theorem lem_vanishing_discrepancies_model_separated [W.IsSeparated] (h₁ : Y₁ ⟶ W) (h₂ : Y₂ ⟶ W)
    (hh₁ : IsBirational h₁) (hh₂ : IsBirational h₂) {y₁ : Y₁} {y₂ : Y₂} {η : W}
    (hη₁ : h₁ (Y₁.componentGenericPoint y₁) = η) (hη₂ : h₂ (Y₂.componentGenericPoint y₂) = η)
    (hR : ∀ f : W.presheaf.stalk η,
      (∃ a, Y₁.presheaf.stalkSpecializes (Y₁.componentGenericPoint_specializes y₁) a =
        h₁.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη₁) f)) ↔
      ∃ a, Y₂.presheaf.stalkSpecializes (Y₂.componentGenericPoint_specializes y₂) a =
        h₂.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq hη₂) f)) :
    h₁ y₁ = h₂ y₂ :=
  apply_eq_of_localRing_eq h₁ h₂ hh₁ hh₂ hη₁ hη₂ (Subring.ext hR)

/-- **Lemma 9.13 (2)**, by `AlgebraicGeometry.neg_one_lt_discrepancy_of_isRegular`. -/
theorem lem_vanishing_discrepancies_snc (hW : AlgebraicGeometry.IsRegular W)
    (hW' : IsExcellentScheme W) (hw : Δ.IsWeilDivisor)
    (hsnc : HasStrictNormalCrossingsSupport Δ.closedSupport) (h1 : ∀ x, Δ x < 1) (h : Y ⟶ W)
    [IsProper h] (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} (hy : coheight y = 1) :
    -1 < discrepancy h hh hω s hΔ y :=
  neg_one_lt_discrepancy_of_isRegular hW hW' hw hsnc h1 h hh hω s hΔ hy

/-- **Lemma 9.13 (3)**, by `AlgebraicGeometry.isKltPair_of_forall_neg_one_lt_discrepancy`. -/
theorem lem_vanishing_discrepancies_one_first_claim (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h)
    (hB : ∀ (hK : IsRatCartier (logCanonicalDivisor (isDualizingComplex_properShriek h ω hω)
        (s.properShriek h hh hω) (crepantDivisor h hh hω s hΔ)))
      (Z : Scheme.{u}) [IsNoetherian Z] [IsNormal Z] (g : Z ⟶ Y) [IsProper g]
      (hg : IsBirational g) (z : Z), coheight z = 1 →
        -1 < discrepancy g hg (isDualizingComplex_properShriek h ω hω)
          (s.properShriek h hh hω) hK z) :
    IsKltPair Δ :=
  isKltPair_of_forall_neg_one_lt_discrepancy hW hω s hw h0 hΔ h hh (hB _)

/-- **Lemma 9.13 (3)**, by `AlgebraicGeometry.isKltPair_of_isRegular`. -/
theorem lem_vanishing_discrepancies_one_normal_crossings (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h) (hY : AlgebraicGeometry.IsRegular Y)
    (hsnc : HasStrictNormalCrossingsSupport (crepantDivisor h hh hω s hΔ).closedSupport)
    (h1 : ∀ y, crepantDivisor h hh hω s hΔ y < 1) : IsKltPair Δ :=
  isKltPair_of_isRegular hW hω s hw h0 hΔ h hh hY hsnc h1

/-- **Lemma 9.13 (3)**, by `AlgebraicGeometry.IsLogResolution.isKltPair_iff`. -/
theorem lem_vanishing_discrepancies_one_log_resolution (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {h : Y ⟶ W} [IsProper h]
    (hh : IsLogResolution h Δ) :
    IsKltPair Δ ↔ (∀ x, Δ x < 1) ∧
      ∀ y, h.IsExceptionalPoint y → -1 < discrepancy h hh.isBirational hω s hΔ y :=
  hh.isKltPair_iff hW hω s hw h0 hΔ

/-- **Lemma 9.13 (5)**, by `AlgebraicGeometry.discrepancy_morphismRestrict` and
`AlgebraicGeometry.discrepancy_eq`. -/
theorem lem_vanishing_discrepancies_local (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (W₁ : W.Opens) [IsNoetherian W₁.toScheme] [IsNoetherian (h ⁻¹ᵁ W₁).toScheme]
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    {Δ₁ : AlgebraicCycle W₁.toScheme ℚ} (hΔ₁ : ∀ x, Δ₁ x = Δ (W₁.ι x))
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ))
    {ω₁ : quasiCoherentDerivedCategory W₁.toScheme} (hω₁ : IsDualizingComplex ω₁.obj)
    (s₁ : RationalSection ω₁.obj) :
    ∃ (hh₁ : IsBirational (h ∣_ W₁)) (hK : IsRatCartier (logCanonicalDivisor hω₁ s₁ Δ₁)),
      ∀ y : (h ⁻¹ᵁ W₁).toScheme,
        discrepancy (h ∣_ W₁) hh₁ hω₁ s₁ hK y = discrepancy h hh hω s hΔ ((h ⁻¹ᵁ W₁).ι y) :=
  ⟨hh.restrict W₁, isRatCartier_logCanonicalDivisor _ hω₁ _ s₁
    (isRatCartier_logCanonicalDivisor_pullback W₁.ι hω
      (isDualizingComplex_pullbackQCoh_of_isOpenImmersion W₁.ι hω) s hΔ₁ hΔ), fun y ↦
      (discrepancy_eq (h ∣_ W₁) (hh.restrict W₁) hω₁ _ s₁ _ _ _ y).trans
        (discrepancy_morphismRestrict h hh W₁ hω s hΔ₁ hΔ y)⟩

end Discrepancies

end

end Lan26m
