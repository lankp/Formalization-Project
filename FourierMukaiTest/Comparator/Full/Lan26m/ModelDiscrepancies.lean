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
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.CanonicalDivisor
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Discrepancy.Basic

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

open NormalModel Stacks.Duality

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
