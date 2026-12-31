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
import SchemeTheory.Divisors.DivisorSheaf.Basic
import SchemeTheory.Divisors.DivisorSheaf.RoundUp
import SchemeTheory.Divisors.RatCartier.Basic
import SchemeTheory.Divisors.StrictNormalCrossings.Basic
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic

/-!
# The solution of the third-tier comparator for [Lan26m]: divisors on normal schemes

The statements of `preprints/Full/Lan26m.lean` on divisors, strict normal crossings, strict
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
