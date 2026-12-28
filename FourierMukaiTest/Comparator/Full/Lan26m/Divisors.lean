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
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorSheaf.RoundUp
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic

/-!
# The solution of the third-tier comparator for [Lan26m]: divisors on normal schemes

The statements of `Preprints/Full/Lan26m.lean` on divisors, strict normal crossings, strict
transforms and round-ups (Remark 9.5 (1) and (2), Lemmas 9.6 and 9.23), proved from the library's
tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Section 9: divisors on normal schemes and strict transforms -/

section Divisors

open Scheme.IdealSheafData (vanishingIdeal)

section

variable {W : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- **Remark 9.5 (1)**, by `AlgebraicGeometry.Scheme.exists_section_iff_forall_orderAt_nonneg`. -/
theorem rem_vanishing_divisors_regular (U : W.Opens) (f : W.GenericFunctions) :
    (∃ s : Γ(W, U), ∀ (η : genericPoints W) (hη : η.1 ∈ U), W.presheaf.germ U η.1 hη s = f η) ↔
      ∀ x ∈ U, coheight x = 1 → 0 ≤ W.orderAt f x :=
  Scheme.exists_section_iff_forall_orderAt_nonneg U f

/-- **Remark 9.5 (1)**, by `AlgebraicGeometry.existsUnique_germ_eq_of_mem_divisorSections`. -/
theorem rem_vanishing_divisors_regular_subsheaf {D : AlgebraicCycle W ℤ} (hD : D ≤ 0)
    {U : W.Opens} {s : Γ(W.genericFunctionsSheaf, U)} (hs : s ∈ divisorSections D U) :
    ∃! r : Γ(W, U), ∀ (η : genericPoints W) (hη : η.1 ∈ U),
      W.presheaf.germ U η.1 hη r = Scheme.genericValues U s η :=
  existsUnique_germ_eq_of_mem_divisorSections hD hs

end

section

variable {Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian Y] {T : Set Y} {Z : Closeds Y}

/-- **Remark 9.5 (2)**, by `AlgebraicGeometry.hasStrictNormalCrossingsSupport_iff`. -/
theorem rem_vanishing_divisors_snc (hY : AlgebraicGeometry.IsRegular Y)
    (hT : ∀ t ∈ T, coheight t = 1) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) :
    HasStrictNormalCrossingsSupport Z ↔ ∀ y : Y, ∃ (rs : List (Y.presheaf.stalk y))
      (e : {t : T // t.1 ⤳ y} ↪ Fin rs.length), IsLocalRing.IsRegularSystemOfParametersList rs ∧
        ∀ t : {t : T // t.1 ⤳ y},
          IdealSheafData.stalk (vanishingIdeal ⟨closure {t.1.1}, isClosed_closure⟩) y =
            Ideal.span {rs.get (e t)} :=
  hasStrictNormalCrossingsSupport_iff hY hT hZ

/-- **Remark 9.5 (2)**, by `AlgebraicGeometry.HasStrictNormalCrossingsSupport.mono`. -/
theorem rem_vanishing_divisors_snc_smaller (hY : AlgebraicGeometry.IsRegular Y)
    (hT : ∀ t ∈ T, coheight t = 1) (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t}) {T' : Set Y}
    (hT' : ∀ t ∈ T', coheight t = 1) {Z' : Closeds Y}
    (hZ' : (Z' : Set Y) = ⋃ t ∈ T', closure {t}) (hle : Z' ≤ Z)
    (h : HasStrictNormalCrossingsSupport Z) : HasStrictNormalCrossingsSupport Z' :=
  h.mono hY hT hZ hT' hZ' hle

end

section StrictTransforms

variable {Y W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W] [IsNormal W] (h : Y ⟶ W) [IsProper h]
  (hh : IsBirational h)

section

variable [AlgebraicGeometry.IsReduced Y]

include hh in
/-- **Lemma 9.6**, by `AlgebraicGeometry.mem_isoOpen_of_coheight_le_one`. -/
theorem lem_vanishing_strict {w : W} (hw : coheight w ≤ 1) : w ∈ h.isoOpen :=
  mem_isoOpen_of_coheight_le_one h hh hw

/-- **Lemma 9.6**, by `AlgebraicGeometry.existsUnique_strictTransform_mem_isoOpen`. -/
theorem lem_vanishing_strict_transform {w : W} (hw : coheight w = 1) :
    (∃! y : Y, h y ∈ h.isoOpen ∧ h y = w ∧ coheight y = 1) ∧
      h (strictTransform h hh hw) ∈ h.isoOpen ∧ h (strictTransform h hh hw) = w ∧
        coheight (strictTransform h hh hw) = 1 :=
  ⟨existsUnique_strictTransform_mem_isoOpen h hh hw, apply_strictTransform_mem_isoOpen h hh hw,
    apply_strictTransform h hh hw, coheight_strictTransform h hh hw⟩

/-- **Lemma 9.6**, by `AlgebraicGeometry.isIso_stalkMap_strictTransform`. -/
theorem lem_vanishing_strict_local_rings {w : W} (hw : coheight w = 1) :
    IsIso (h.stalkMap (strictTransform h hh hw)) :=
  isIso_stalkMap_strictTransform h hh hw

/-- **Lemma 9.6**, by `AlgebraicGeometry.isExceptionalPoint_iff_forall_ne_strictTransform`. -/
theorem lem_vanishing_strict_exceptional {y : Y} :
    h.IsExceptionalPoint y ↔
      coheight y = 1 ∧ ∀ (w : W) (hw : coheight w = 1), y ≠ strictTransform h hh hw :=
  isExceptionalPoint_iff_forall_ne_strictTransform h hh

end

/-- **Lemma 9.6**, by `AlgebraicGeometry.ratCartierPullback_strictTransform`. -/
theorem lem_vanishing_strict_coefficients [AlgebraicGeometry.IsNoetherian Y] [IsNormal Y]
    {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D) {w : W} (hw : coheight w = 1) :
    ratCartierPullback h hh.isMaximallyDominating hD (strictTransform h hh hw) = D w :=
  ratCartierPullback_strictTransform h hh hD hw

end StrictTransforms

section RoundUp

variable {W Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W] [IsNormal W]
  [AlgebraicGeometry.IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
  {N : AlgebraicCycle W ℤ} (hN : IsRatCartier N.toRat) {A : AlgebraicCycle Y ℚ}

/-- **Lemma 9.23**, by `AlgebraicGeometry.isDivisorSection_roundUp_iff`. -/
theorem lem_vanishing_round_up (hA : ∀ y : Y, coheight y = 1 → -1 < A y)
    (hA' : ∀ (w : W) (hw : coheight w = 1), A (strictTransform h hh hw) ≤ 0) (U : W.Opens)
    (f : W.GenericFunctions) :
    IsDivisorSection (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp (h ⁻¹ᵁ U)
      (h.genericPullback hh.isMaximallyDominating f) ↔ IsDivisorSection N U f :=
  isDivisorSection_roundUp_iff h hh hN hA hA' U f

/-- **Lemma 9.23**, by `AlgebraicGeometry.existsUnique_divisorSheaf_iso_pushforward_roundUp`. -/
theorem lem_vanishing_round_up_sheaves (hA : ∀ y : Y, coheight y = 1 → -1 < A y)
    (hA' : ∀ (w : W) (hw : coheight w = 1), A (strictTransform h hh hw) ≤ 0) :
    ∃! e : divisorSheaf N ≅ (Scheme.Modules.pushforward h).obj
        (divisorSheaf (ratCartierPullback h hh.isMaximallyDominating hN + A).roundUp),
      ∀ (U : W.Opens) (s : Γ(divisorSheaf N, U)),
        divisorSheafValues _ (h ⁻¹ᵁ U) (e.hom.app U s) =
          h.genericPullback hh.isMaximallyDominating (divisorSheafValues N U s) :=
  existsUnique_divisorSheaf_iso_pushforward_roundUp h hh hN hA hA'

end RoundUp

end Divisors

end

end Lan26m
