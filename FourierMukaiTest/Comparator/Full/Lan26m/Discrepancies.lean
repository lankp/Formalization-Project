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
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.LocalRing
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Restrict
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.StrictNormalCrossings
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Crepant
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.LogResolution
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LocalRing

/-!
# The solution of the third-tier comparator for [Lan26m]: discrepancies

The statements of `Preprints/Full/Lan26m.lean` on discrepancies (Lemma 9.13),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe w u

/-! ### Section 9: discrepancies -/

section Discrepancies

open Stacks.Duality AlgebraicGeometry.Scheme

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
