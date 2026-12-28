/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Affine.Defs
import FourierMukai.AlgebraicSpace.Birational.Defs
import FourierMukai.AlgebraicSpace.Coherent.Supported.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.AlgebraicSpace.EtaleLocalRing.Defs
import FourierMukai.AlgebraicSpace.EulerCharacteristic.Defs
import FourierMukai.AlgebraicSpace.FieldSpaceRingHom.Defs
import FourierMukai.AlgebraicSpace.Localization.Defs
import FourierMukai.AlgebraicSpace.OverRat.Defs
import FourierMukai.AlgebraicSpace.QuasiExcellent.Defs
import FourierMukai.AlgebraicSpace.ZariskiSite.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.DirectImageLocalization.AcyclicChain.Defs
import FourierMukai.DirectImageLocalization.BaseIdeal.Defs
import FourierMukai.DirectImageLocalization.Defs
import FourierMukai.DirectImageLocalization.Koszul.Defs
import FourierMukai.DirectImageLocalization.Limits.Defs
import FourierMukai.DirectImageLocalization.Linear.Defs
import FourierMukai.DirectImageLocalization.LocalReduction.Defs
import FourierMukai.DirectImageLocalization.ZariskiSite.Defs
import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.RetractDense.Defs
import FourierMukai.ForMathlib.FieldTheory.KummerExtension.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CrepantDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorFunctions.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Hurwitz.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyBig.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.FieldTrace.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.KummerCover.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LogResolution.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Discrepancy.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver.Defs
import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.Toric.Space.Defs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingSheafProductFactor
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Duality.Compactification.ShriekComposition
import StacksFrontier.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DerivedStalkModel
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.FiniteTwistedInverseImage
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekDualizingComplexOfCharts
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekEtale
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.Containing
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.BlowupPropernessAndStrictTransformImage
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionStructureSheafCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdealOrderIso
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDevissageFiltration
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportTriangulated
import StacksFrontier.AlgebraicGeometry.Spaces.Dimension
import StacksFrontier.AlgebraicGeometry.Spaces.FormalFunctionsGeometricStalk
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackCompositionPullbackData
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTopDegree
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSingleCounit
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.InfinitesimalNeighbourhoodImmersion
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
import StacksFrontier.CategoryTheory.Triangulated.Quotient
import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.RingTheory.Dualizing.Complex
import StacksFrontier.RingTheory.Excellent.Basic
import StacksFrontier.RingTheory.Henselian.HenselizationCompletion
import StacksFrontier.RingTheory.Henselian.StrictHenselization.OfHenselization
import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters.Regular
import StacksFrontier.RingTheory.Regular.RegularRingHom
import StacksFrontier.RingTheory.RegularLocalRing.SystemOfParameters
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorFunctions.RegularBaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.RegularPullback
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.RegularCodimensionOne

/-!
# The solution of the third-tier comparator for [Lan26m]: regular morphisms and divisors

The statements of `Preprints/Full/Lan26m.lean` on regular morphisms and the pullback of divisors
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
