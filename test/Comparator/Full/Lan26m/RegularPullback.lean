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
import SchemeTheory.Divisors.DivisorFunctions.RegularBaseChange
import SchemeTheory.Divisors.RegularPullback.Basic
import SchemeTheory.Divisors.StrictNormalCrossings.RegularPullback
import SchemeTheory.MorphismsOfSchemes.Regular
import SchemeTheory.MorphismsOfSchemes.RegularCodimensionOne

/-!
# The solution of the third-tier comparator for [Lan26m]: regular morphisms and divisors

The statements of `preprints/Full/Lan26m.lean` on regular morphisms and the pullback of divisors
(Reminder 9.26, Lemma 9.27, Remark 9.29 and Lemma 9.30), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Section 9: regular morphisms and divisors -/

section RegularPullback

open Scheme.IdealSheafData (vanishingIdeal)

variable {X Y : Scheme.{u}} {p : X ⟶ Y}

/-- **Reminder 9.26**, by `AlgebraicGeometry.ringKrullDim_stalk_eq_add_of_flat`. -/
theorem remind_vanishing_regular [IsLocallyNoetherian X] [IsLocallyNoetherian Y] [Flat p] (x : X) :
    ringKrullDim (X.presheaf.stalk x) = ringKrullDim (Y.presheaf.stalk (p x)) +
      ringKrullDim (X.presheaf.stalk x ⧸
        (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom) :=
  ringKrullDim_stalk_eq_add_of_flat x

/-- **Reminder 9.26**, by
`AlgebraicGeometry.Scheme.Hom.IsRegular.isRegularLocalRing_stalk_quotient`. -/
theorem remind_vanishing_regular_fibres (hp : p.IsRegular) (x : X) :
    IsRegularLocalRing (X.presheaf.stalk x ⧸
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom) :=
  hp.isRegularLocalRing_stalk_quotient x

/-- **Reminder 9.26**, by `AlgebraicGeometry.Scheme.Hom.IsRegular.isRegular_source`. -/
theorem remind_vanishing_regular_ascent [IsLocallyNoetherian X] (hp : p.IsRegular)
    (hY : AlgebraicGeometry.IsRegular Y) : AlgebraicGeometry.IsRegular X :=
  hp.isRegular_source hY

/-- **Reminder 9.26**, by `AlgebraicGeometry.Scheme.Hom.IsRegular.of_isPullback`. -/
theorem remind_vanishing_regular_base_change {X' Y' : Scheme.{u}} {q : X' ⟶ Y'} {g' : X' ⟶ X}
    {g : Y' ⟶ Y} [IsLocallyNoetherian X] [LocallyOfFiniteType g] (h : IsPullback g' q p g)
    (hp : p.IsRegular) : q.IsRegular :=
  hp.of_isPullback h

section NormalCrossings

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y] {T : Set Y} {Z : Closeds Y}

/-- **Lemma 9.27**, by `AlgebraicGeometry.comap_vanishingIdeal_closure_and_pairwiseDisjoint`. -/
theorem lem_vanishing_snc_base_change (hp : p.IsRegular) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) (h : HasStrictNormalCrossingsSupport Z) {t : Y}
    (ht : t ∈ T) :
    (vanishingIdeal ⟨closure {t}, isClosed_closure⟩).comap p =
        vanishingIdeal ⟨p ⁻¹' closure {t}, isClosed_closure.preimage p.continuous⟩ ∧
      p ⁻¹' closure {t} = ⋃ t' ∈ {t' : X | coheight t' = 1 ∧ p t' = t}, closure {t'} ∧
      {t' : X | coheight t' = 1 ∧ p t' = t}.PairwiseDisjoint fun t' ↦ closure {t'} :=
  comap_vanishingIdeal_closure_and_pairwiseDisjoint hp hT hZ h ht

/-- **Lemma 9.27**, by `AlgebraicGeometry.eq_of_mem_preimage_closure`. -/
theorem lem_vanishing_snc_base_change_indices (hp : p.IsRegular) (hT : ∀ t ∈ T, coheight t = 1)
    (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) (h : HasStrictNormalCrossingsSupport Z) {t₁ t₂ : Y}
    (h₁ : t₁ ∈ T) (h₂ : t₂ ∈ T) {t' : X} (ht' : coheight t' = 1) (h₁' : p t' ∈ closure {t₁})
    (h₂' : p t' ∈ closure {t₂}) : t₁ = t₂ :=
  eq_of_mem_preimage_closure hp hT hZ h h₁ h₂ ht' h₁' h₂'

/-- **Lemma 9.27**, by `AlgebraicGeometry.HasStrictNormalCrossingsSupport.preimage`. -/
theorem lem_vanishing_snc_base_change_sum (hp : p.IsRegular)
    (h : HasStrictNormalCrossingsSupport Z) :
    HasStrictNormalCrossingsSupport (Z.preimage p.continuous) :=
  h.preimage hp

end NormalCrossings

section

variable [IsNormal X] [IsNormal Y] [IsLocallyNoetherian X] [AlgebraicGeometry.IsNoetherian Y]

open scoped Classical in
/-- **Lemma 9.27**, by `AlgebraicGeometry.ratCartierPullback_apply_of_isRegular`. -/
theorem lem_vanishing_snc_base_change_pullback (hp : p.IsRegular)
    (hY : AlgebraicGeometry.IsRegular Y) {B : AlgebraicCycle Y ℚ} (hB : B.IsWeilDivisor) {T : Set Y}
    (hBT : B.support ⊆ T) :
    ∃ (hh : IsMaximallyDominating p) (hC : IsRatCartier B), ∀ x : X,
      ratCartierPullback p hh hC x = if coheight x = 1 ∧ p x ∈ T then B (p x) else 0 := by
  have := hp.flat
  exact ⟨isMaximallyDominating_of_flat p, isRatCartier_of_isRegular hY hB,
    ratCartierPullback_apply_of_isRegular hp _ hY hB hBT⟩

/-- **Lemma 9.27**, by `AlgebraicGeometry.roundUp_ratCartierPullback_of_isRegular`. -/
theorem lem_vanishing_snc_base_change_rounding (hp : p.IsRegular)
    (hY : AlgebraicGeometry.IsRegular Y) {B : AlgebraicCycle Y ℚ} (hB : B.IsWeilDivisor) :
    ∃ (hh : IsMaximallyDominating p) (hC : IsRatCartier B) (hC' : IsRatCartier B.roundUp.toRat),
      (ratCartierPullback p hh hC).roundUp.toRat = ratCartierPullback p hh hC' := by
  have := hp.flat
  exact ⟨isMaximallyDominating_of_flat p, _, _, roundUp_ratCartierPullback_of_isRegular hp _ hY hB⟩

end

section TwoCases

variable [IsLocallyNoetherian X] [IsLocallyNoetherian Y]

/-- **Remark 9.29**, by `AlgebraicGeometry.Scheme.Hom.IsRegular.coheight_eq_one_or_eq_zero`. -/
theorem rem_vanishing_regular_pullback_cases (hp : p.IsRegular) {x : X} (h : coheight x = 1) :
    (coheight (p x) = 1 ∧
      (IsLocalRing.maximalIdeal (Y.presheaf.stalk (p x))).map (p.stalkMap x).hom =
        IsLocalRing.maximalIdeal (X.presheaf.stalk x)) ∨ coheight (p x) = 0 :=
  hp.coheight_eq_one_or_eq_zero h

/-- **Remark 9.29**, by `AlgebraicGeometry.Scheme.Hom.IsRegular.irreducible_stalkMap`. -/
theorem rem_vanishing_regular_pullback_uniformizer [IsNormal X] [IsNormal Y] (hp : p.IsRegular)
    {x : X} (h : coheight x = 1) (h' : coheight (p x) = 1) {ϖ : Y.presheaf.stalk (p x)}
    (hϖ : Irreducible ϖ) : Irreducible ((p.stalkMap x).hom ϖ) :=
  hp.irreducible_stalkMap h h' hϖ

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] in
/-- **Remark 9.29**, by `AlgebraicGeometry.Scheme.Hom.isUnit_stalkMap_of_coheight_eq_zero`. -/
theorem rem_vanishing_regular_pullback_units [AlgebraicGeometry.IsReduced Y] (x : X)
    (h : coheight (p x) = 0) {a : Y.presheaf.stalk (p x)} (ha : a ≠ 0) :
    IsUnit ((p.stalkMap x).hom a) :=
  Scheme.Hom.isUnit_stalkMap_of_coheight_eq_zero x h ha

omit [IsLocallyNoetherian X] [IsLocallyNoetherian Y] in
/-- **Remark 9.29**, by `AlgebraicGeometry.Scheme.Hom.IsRegular.mapsTo_genericPoints`. -/
theorem rem_vanishing_regular_pullback_generic_points (hp : p.IsRegular) :
    Set.MapsTo p (genericPoints X) (genericPoints Y) :=
  hp.mapsTo_genericPoints

/-- **Remark 9.29**, by `AlgebraicGeometry.ratCartierPullback_eq_regularPullback`. -/
theorem rem_vanishing_regular_pullback [IsNormal X] [IsNormal Y] (hp : p.IsRegular)
    {D : AlgebraicCycle Y ℚ} (hD : IsRatCartier D) :
    ∃ hh : IsMaximallyDominating p, ratCartierPullback p hh hD = D.regularPullback hp := by
  have := hp.flat
  exact ⟨isMaximallyDominating_of_flat p, ratCartierPullback_eq_regularPullback hp _ hD⟩

/-- **Remark 9.29**, by `AlgebraicGeometry.AlgebraicCycle.finite_support_regularPullback`. -/
theorem rem_vanishing_regular_pullback_finiteness [CompactSpace X] (hp : p.IsRegular)
    (D : AlgebraicCycle Y ℚ) : (D.regularPullback hp).support.Finite :=
  D.finite_support_regularPullback hp

/-- **Remark 9.29**, by `AlgebraicGeometry.coheight_eq_one_of_mem_genericPoints_fiber`. -/
theorem rem_vanishing_regular_pullback_converse [Flat p] {y : Y} (hy : coheight y = 1)
    {z : p.fiber y} (hz : z ∈ genericPoints (p.fiber y)) : coheight (p.fiberι y z) = 1 :=
  coheight_eq_one_of_mem_genericPoints_fiber hy hz

end TwoCases

section DivisorialModules

variable [AlgebraicGeometry.IsIntegral X] [IsNormal X] [IsLocallyNoetherian X] [IsAffine X]

/-- **Lemma 9.30 (1)**, by `AlgebraicGeometry.divisorFunctions_ne_bot_and_fg`. -/
theorem lem_vanishing_divisorial_base_change_finite (D : AlgebraicCycle X ℤ) :
    divisorFunctions D (⊤ : X.Opens) ≠ ⊥ ∧ (divisorFunctions D (⊤ : X.Opens)).FG :=
  divisorFunctions_ne_bot_and_fg D

/-- **Lemma 9.30 (2)**, by `AlgebraicGeometry.mem_span_stalk_divisorFunctions_iff`. -/
theorem lem_vanishing_divisorial_base_change_stalk (D : AlgebraicCycle X ℤ) {x : X}
    (hx : coheight x = 1) {f : X.functionField} :
    f ∈ Submodule.span (X.presheaf.stalk x)
        (divisorFunctions D (⊤ : X.Opens) : Set X.functionField) ↔ f = 0 ∨ -D x ≤ X.ord f x :=
  mem_span_stalk_divisorFunctions_iff D hx

/-- **Lemma 9.30 (3)**, by `AlgebraicGeometry.span_image_divisorFunctions_eq`. -/
theorem lem_vanishing_divisorial_base_change_regular {X' : Scheme.{u}}
    [AlgebraicGeometry.IsIntegral X'] [IsNormal X'] [IsLocallyNoetherian X'] [IsAffine X']
    {q : X' ⟶ X} [IsMaximallyDominating q] (hq : q.IsRegular) (D : AlgebraicCycle X ℤ) :
    Submodule.span Γ(X', ⊤) (functionFieldMap q '' divisorFunctions D (⊤ : X.Opens)) =
      divisorFunctions (D.regularPullback hq) (⊤ : X'.Opens) :=
  span_image_divisorFunctions_eq hq D

end DivisorialModules

end RegularPullback

end

end Lan26m
