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
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.BaseChange
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Composition
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.DualizingOpenImmersion

/-!
# The solution of the third-tier comparator for [Lan26m]: canonical divisors and pairs

The statements of `preprints/Full/Lan26m.lean` on the choice of the canonical divisor (Lemma 9.10
and Remark 9.11), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry DCAG.Duality

universe u

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {W Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian Y] [IsNormal W] [IsNormal Y]
  {ω ω' : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- **Lemma 9.10 (1)**, by
`AlgebraicGeometry.canonicalDivisor_comp`. -/
theorem lem_vanishing_same_section_composition [IsNoetherian Y'] [IsNormal Y'] (g : Y' ⟶ Y)
    (h : Y ⟶ W) [IsProper g] [IsProper h] (hg : IsBirational g) (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    canonicalDivisor (g ≫ h) (hg.comp hh) hω s =
      canonicalDivisor g hg (isDualizingComplex_properShriek h ω hω)
        (s.properShriek h hh hω) :=
  canonicalDivisor_comp g h hg hh hω s

/-- **Lemma 9.10 (2)**, by
`AlgebraicGeometry.canonicalDivisor_morphismRestrict`. -/
theorem lem_vanishing_same_section_open (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (W₁ : W.Opens)
    [IsNoetherian W₁.toScheme] [IsNoetherian (h ⁻¹ᵁ W₁).toScheme] :
    ∃ hω₁ : IsDualizingComplex ((pullbackQCoh W₁.ι).obj ω).obj, ∀ y : (h ⁻¹ᵁ W₁).toScheme,
      canonicalDivisor (h ∣_ W₁) (hh.restrict W₁) hω₁ (s.pullback W₁.ι) y =
        canonicalDivisor h hh hω s y.1 :=
  ⟨isDualizingComplex_pullbackQCoh_of_isOpenImmersion W₁.ι hω,
    canonicalDivisor_morphismRestrict h hh hω s W₁⟩

/-- **Lemma 9.10 (3)**, by
`AlgebraicGeometry.isRatCartier_logCanonicalDivisor`. -/
theorem lem_vanishing_same_section_choices (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) (s : RationalSection ω.obj) (s' : RationalSection ω'.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    IsRatCartier (logCanonicalDivisor hω' s' Δ) :=
  isRatCartier_logCanonicalDivisor hω hω' s s' hΔ

/-- **Lemma 9.10 (3)**, by
`AlgebraicGeometry.discrepancy_eq`. -/
theorem lem_vanishing_same_section_choices_discrepancies (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ω'.obj)
    (s : RationalSection ω.obj) (s' : RationalSection ω'.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ))
    (hΔ' : IsRatCartier (logCanonicalDivisor hω' s' Δ)) (y : Y) :
    discrepancy h hh hω s hΔ y = discrepancy h hh hω' s' hΔ' y :=
  discrepancy_eq h hh hω hω' s s' hΔ hΔ' y

/-- **Remark 9.11**, by
`AlgebraicGeometry.isPair_iff`. -/
theorem rem_vanishing_pairs_choices (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) :
    IsPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ IsRatCartier (logCanonicalDivisor hω s Δ) :=
  isPair_iff hω s

/-- **Remark 9.11**, by
`AlgebraicGeometry.isKltPair_iff`. -/
theorem rem_vanishing_pairs_choices_klt (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) :
    IsKltPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
      ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
        (hh : IsBirational h) (y : Y), coheight y = 1 → -1 < discrepancy h hh hω s hΔ y :=
  isKltPair_iff hω s

/-- **Remark 9.11**, by
`AlgebraicGeometry.isCanonicalPair_iff`. -/
theorem rem_vanishing_pairs_choices_canonical (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) :
    IsCanonicalPair Δ ↔ Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧ (∀ x, Δ x ≤ 1) ∧
      ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
        ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
          (hh : IsBirational h) (y : Y), h.IsExceptionalPoint y →
            0 ≤ discrepancy h hh hω s hΔ y :=
  isCanonicalPair_iff hω s

/-- **Remark 9.11**, by
`AlgebraicGeometry.isKltType_iff`. -/
theorem rem_vanishing_pairs_choices_klt_type (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) :
    IsKltType W ↔ IsExcellentOverRat W ∧ ∃ Δ : AlgebraicCycle W ℚ, Δ.IsWeilDivisor ∧ 0 ≤ Δ ∧
      ∃ hΔ : IsRatCartier (logCanonicalDivisor hω s Δ),
        ∀ (Y : Scheme.{u}) [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
          (hh : IsBirational h) (y : Y), coheight y = 1 → -1 < discrepancy h hh hω s hΔ y :=
  isKltType_iff hω s

end

end Lan26m
