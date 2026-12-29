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
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.NormalModel.CanonicalDivisor
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.NormalModel.Discrepancy.Basic

/-!
# The solution of the third-tier comparator for [Lan26m]: canonical divisors of models

The statements of `Preprints/Full/Lan26m.lean` on canonical divisors of models and their
discrepancies (Section 10), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Remark 10.4, Lemma 10.9 (2) and (3) and Lemma 10.11 (1): canonical divisors -/

section CanonicalDivisors

open NormalModel DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {X : Scheme.{u}}

/-- **Remark 10.4 (1)**, by
`AlgebraicGeometry.NormalModel.subsingleton_hom`. -/
theorem subsec_klt_models_conventions_unique [IsIntegral X] (V' V : NormalModel X) :
    Subsingleton (V' ⟶ V) :=
  NormalModel.subsingleton_hom V' V

/-- **Remark 10.4 (1)**, by
`AlgebraicGeometry.NormalModel.instIsProperScheme`. -/
theorem subsec_klt_models_conventions_unique_proper {V V' : NormalModel X} (ψ : V' ⟶ V) :
    IsProper (Hom.scheme ψ) :=
  inferInstance

/-- **Remark 10.4 (1)**, by
`AlgebraicGeometry.NormalModel.isBirational_scheme`. -/
theorem subsec_klt_models_conventions_unique_birational [IsIntegral X] {V' V : NormalModel X}
    (ψ : V' ⟶ V) : IsBirational (Hom.scheme ψ) :=
  NormalModel.isBirational_scheme ψ

/-- **Remark 10.4 (2)**, for normal models, by
`AlgebraicGeometry.NormalModel.exists_hom_hom`. -/
theorem subsec_klt_models_conventions_dominate_normal [IsNoetherian X] [IsNormal X]
    (hX : IsExcellentScheme X) (V V' : NormalModel X) :
    ∃ V'' : NormalModel X, Nonempty (V'' ⟶ V) ∧ Nonempty (V'' ⟶ V') :=
  NormalModel.exists_hom_hom hX V V'

variable [IsIntegral X] [IsNoetherian X] [IsNormal X] {ω : quasiCoherentDerivedCategory X}
  (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) {V V' V'' : NormalModel X}

/-- **Remark 10.4 (3)**, by
`AlgebraicGeometry.NormalModel.canonicalDivisor_eq_canonicalDivisor_scheme`. -/
theorem subsec_klt_models_conventions_canonical_divisor (ψ : V' ⟶ V) :
    canonicalDivisor V'.ρ V'.isBirational hω s =
      canonicalDivisor (Hom.scheme ψ) (isBirational_scheme ψ)
        (isDualizingComplex_properShriek V.ρ ω hω) (s.properShriek V.ρ V.isBirational hω) :=
  NormalModel.canonicalDivisor_eq_canonicalDivisor_scheme hω s ψ

/-- **Remark 10.4 (3)**, by
`AlgebraicGeometry.NormalModel.canonicalDivisor_apply_strictTransform`. -/
theorem subsec_klt_models_conventions_canonical_strict_transforms (ψ : V' ⟶ V) {y : V.scheme}
    (hy : coheight y = 1) :
    canonicalDivisor V'.ρ V'.isBirational hω s
        (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy) =
      canonicalDivisor V.ρ V.isBirational hω s y :=
  NormalModel.canonicalDivisor_apply_strictTransform hω s ψ hy

/-- **Remark 10.4 (3)**, by
`AlgebraicGeometry.NormalModel.canonicalDivisor_sub_ratCartierPullback_apply`. -/
theorem subsec_klt_models_conventions_canonical_discrepancies (ψ : V' ⟶ V)
    {B : AlgebraicCycle V.scheme ℚ}
    (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B)) (y : V'.scheme) :
    canonicalDivisor V'.ρ V'.isBirational hω s y -
        ratCartierPullback (Hom.scheme ψ) (isBirational_scheme ψ).isMaximallyDominating hB y =
      discrepancy (Hom.scheme ψ) (isBirational_scheme ψ) (isDualizingComplex_properShriek V.ρ ω hω)
        (s.properShriek V.ρ V.isBirational hω) hB y :=
  NormalModel.canonicalDivisor_sub_ratCartierPullback_apply hω s ψ hB y

/-- **Lemma 10.11 (1)**, by
`AlgebraicGeometry.NormalModel.pushforward_canonicalDivisor`. -/
theorem lem_klt_models_push_push_canonical [X.IsSeparated] (ψ : V' ⟶ V) :
    V'.birationalTransform V (canonicalDivisor V'.ρ V'.isBirational hω s) =
      canonicalDivisor V.ρ V.isBirational hω s :=
  NormalModel.pushforward_canonicalDivisor hω s ψ

variable [X.IsSeparated] {B : AlgebraicCycle V.scheme ℚ}
  (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B))

/-- **Lemma 10.9 (2)**, by
`AlgebraicGeometry.NormalModel.IsBirationalTransform.canonicalDivisor_apply_eq`. -/
theorem lem_klt_models_transforms_canonical_coefficients (hX : IsExcellentScheme X) {y : V.scheme}
    {y' : V'.scheme} (h : IsBirationalTransform y y') :
    canonicalDivisor V'.ρ V'.isBirational hω s y' =
      canonicalDivisor V.ρ V.isBirational hω s y :=
  h.canonicalDivisor_apply_eq hX hω s

/-- **Lemma 10.9 (2)**, by
`AlgebraicGeometry.NormalModel.birationalTransform_canonicalDivisor`. -/
theorem lem_klt_models_transforms_canonical_divisors (hX : IsExcellentScheme X)
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y') :
    V.birationalTransform V' (canonicalDivisor V.ρ V.isBirational hω s) =
      canonicalDivisor V'.ρ V'.isBirational hω s :=
  NormalModel.birationalTransform_canonicalDivisor hX hω s H

omit [IsNormal X] in
/-- **Lemma 10.9 (2)**, by
`AlgebraicGeometry.NormalModel.birationalTransform_principalCycle_of_forall`. -/
theorem lem_klt_models_transforms_canonical_functions
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y')
    (f : X.GenericFunctions) :
    V.birationalTransform V'
        (principalCycle (V.ρ.genericPullback V.isBirational.isMaximallyDominating f)) =
      principalCycle (V'.ρ.genericPullback V'.isBirational.isMaximallyDominating f) :=
  NormalModel.birationalTransform_principalCycle_of_forall H f

/-- **Lemma 10.9 (2)**, by
`AlgebraicGeometry.NormalModel.isRatLinearlyEquivalent_birationalTransform`. -/
theorem lem_klt_models_transforms_canonical_equivalence
    (H : ∀ y' : V'.scheme, coheight y' = 1 → ∃ y : V.scheme, IsBirationalTransform y y')
    {D D' : AlgebraicCycle V.scheme ℚ} (h : IsRatLinearlyEquivalent D D') :
    IsRatLinearlyEquivalent (V.birationalTransform V' D) (V.birationalTransform V' D') :=
  NormalModel.isRatLinearlyEquivalent_birationalTransform H h

/-- **Lemma 10.9 (3)**, by
`AlgebraicGeometry.NormalModel.coeff_eq_of_localSubring_eq`. -/
theorem lem_klt_models_transforms_discrepancy_independence (hX : IsExcellentScheme X)
    {V₁ V₂ V₁' V₂' : NormalModel X} (p₁ : V₁' ⟶ V) (p₁' : V₁' ⟶ V₁) (p₂ : V₂' ⟶ V)
    (p₂' : V₂' ⟶ V₂) {y₁ : V₁.scheme} {y₂ : V₂.scheme} (hy₁ : coheight y₁ = 1)
    (hy₂ : coheight y₂ = 1) (h : V₁.localSubring y₁ = V₂.localSubring y₂) :
    canonicalDivisor V₁'.ρ V₁'.isBirational hω s
          (strictTransform (Hom.scheme p₁') (isBirational_scheme p₁') hy₁) -
        ratCartierPullback (Hom.scheme p₁) (isBirational_scheme p₁).isMaximallyDominating hB
          (strictTransform (Hom.scheme p₁') (isBirational_scheme p₁') hy₁) =
      canonicalDivisor V₂'.ρ V₂'.isBirational hω s
          (strictTransform (Hom.scheme p₂') (isBirational_scheme p₂') hy₂) -
        ratCartierPullback (Hom.scheme p₂) (isBirational_scheme p₂).isMaximallyDominating hB
          (strictTransform (Hom.scheme p₂') (isBirational_scheme p₂') hy₂) :=
  NormalModel.coeff_eq_of_localSubring_eq hX hω s hB p₁ p₁' p₂ p₂' hy₁ hy₂ h

/-- **Lemma 10.9 (3)**, by
`AlgebraicGeometry.NormalModel.coeff_eq_discrepancy`. -/
theorem lem_klt_models_transforms_discrepancy_value (hX : IsExcellentScheme X) (p : V'' ⟶ V)
    (p' : V'' ⟶ V') {y : V'.scheme} (hy : coheight y = 1) :
    canonicalDivisor V''.ρ V''.isBirational hω s
          (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) -
        ratCartierPullback (Hom.scheme p) (isBirational_scheme p).isMaximallyDominating hB
          (strictTransform (Hom.scheme p') (isBirational_scheme p') hy) =
      NormalModel.discrepancy hX hω s hB hy :=
  NormalModel.coeff_eq_discrepancy hX hω s hB p p' hy

/-- **Lemma 10.9 (3)**, by
`AlgebraicGeometry.NormalModel.IsBirationalTransform.discrepancy_eq_neg`. -/
theorem lem_klt_models_transforms_discrepancy_transforms (hX : IsExcellentScheme X) {y : V.scheme}
    {y' : V'.scheme} (h : IsBirationalTransform y y') :
    NormalModel.discrepancy hX hω s hB h.coheight_eq_one' = -B y :=
  h.discrepancy_eq_neg hX hω s hB

/-- **Lemma 10.9 (3)**, by
`AlgebraicGeometry.NormalModel.isKltPair_iff_forall_neg_one_lt_discrepancy`. -/
theorem lem_klt_models_transforms_discrepancy_klt (hX : IsExcellentScheme X) (hw : B.IsWeilDivisor)
    (h0 : 0 ≤ B) :
    IsKltPair B ↔ ∀ (V' : NormalModel X) (y : V'.scheme) (hy : coheight y = 1),
      -1 < NormalModel.discrepancy hX hω s hB hy :=
  NormalModel.isKltPair_iff_forall_neg_one_lt_discrepancy hX hω s hB hw h0

end CanonicalDivisors

end

end Lan26m
