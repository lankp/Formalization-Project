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
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.BaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Composition
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.DualizingOpenImmersion

/-!
# The solution of the third-tier comparator for [Lan26m]: canonical divisors and pairs

The statements of `Preprints/Full/Lan26m.lean` on the choice of the canonical divisor (Lemma 9.10
and Remark 9.11), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry Stacks.Duality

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
