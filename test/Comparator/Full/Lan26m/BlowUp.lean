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
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.BlowupNowhereDense
import SchemeTheory.CohomologyOfSchemes.FibreDimension
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RegularShiftedInvertible
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Birational.DirectImage
import SchemeTheory.Divisors.ExceptionalCartier
import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
import SchemeTheory.Divisors.ReesAlgebra.Projective
import SchemeTheory.Divisors.EffectiveCartierComplement

/-!
# The solution of the third-tier comparator for [Lan26m]: blow-ups and dualizing complexes

The statements of `preprints/Full/Lan26m.lean` on blow-ups and on dualizing complexes of schemes
(Section 8), proved from the library's tagged theorems and those of AxiomMath.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

section BlowUp

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- **Reminder 8.6**, by
AxiomMath's `AlgebraicGeometry.isProjective_blowUpToBase` and
`AlgebraicGeometry.isIso_blowUp_restrict_compl_support`. -/
theorem remind_blow_up [IsNoetherian X] :
    IsProjective (blowUpToBase I) ∧ IsIso (blowUpToBase I ∣_ I.support.compl) :=
  ⟨isProjective_blowUpToBase I fun U ↦
      (IsLocallyNoetherian.component_noetherian U).noetherian (I.ideal U),
    isIso_blowUp_restrict_compl_support I⟩

/-- **Reminder 8.6**, by
AxiomMath's `DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal` and
`DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor`, and
`AlgebraicGeometry.Scheme.IdealSheafData.dense_blowUpToBase_preimage_compl_support`. -/
theorem remind_blow_up_exceptional_divisor :
    DCAG.Divisors.IsEffectiveCartierDivisor (I.comap (blowUpToBase I)) ∧
      Scheme.Opens.IsSchemeTheoreticallyDense (I.comap (blowUpToBase I)).support.compl ∧
      Dense (blowUpToBase I ⁻¹ᵁ I.support.compl : Set (blowUp I)) :=
  ⟨DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I,
    DCAG.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor _
      (DCAG.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I),
    I.dense_blowUpToBase_preimage_compl_support⟩

/-- **Reminder 8.6**, by
`AlgebraicGeometry.Scheme.IdealSheafData.isBirational_blowUpToBase_of_isNowhereDense` and
`AlgebraicGeometry.Scheme.IdealSheafData.dense_and_dense_and_isIso_blowUpToBase`. -/
theorem remind_blow_up_birational [IsNoetherian X] (hI : IsNowhereDense (I.support : Set X)) :
    IsProjective (blowUpToBase I) ∧ IsBirational (blowUpToBase I) ∧
      Dense (I.support.compl : Set X) ∧
      Dense (blowUpToBase I ⁻¹ᵁ I.support.compl : Set (blowUp I)) ∧
      IsIso (blowUpToBase I ∣_ I.support.compl) :=
  ⟨(remind_blow_up I).1, Scheme.IdealSheafData.isBirational_blowUpToBase_of_isNowhereDense hI,
    Scheme.IdealSheafData.dense_and_dense_and_isIso_blowUpToBase hI⟩

end BlowUp

section ProperMorphisms

/-- **Remark 8.19**, by
`AlgebraicGeometry.IsBirational.isIso_app`. -/
theorem rem_birational_definitions_structure_sheaf {W Y : Scheme.{u}} {h : Y ⟶ W}
    (hh : IsBirational h) [IsProper h] [IsLocallyNoetherian W] [IsNormal W] [IsReduced Y]
    (U : W.Opens) : IsIso (h.app U) :=
  hh.isIso_app U

/-- **Remark A.8**, by
`AlgebraicGeometry.fiberDimension_le_of_isZero_rightDerived_pushforward`. -/
theorem rem_cd2_shen_sun_converse {V S : Scheme.{u}} (g : V ⟶ S) [IsProper g]
    [IsLocallyNoetherian S] {d : ℕ}
    (h : ∀ (G : V.Modules), G.IsCoherent → ∀ i : ℕ, d < i →
      Limits.IsZero (((Scheme.Modules.pushforward g).rightDerived i).obj G)) (s : S) :
    g.fiberDimension s ≤ d :=
  fiberDimension_le_of_isZero_rightDerived_pushforward g h s

end ProperMorphisms

section Dualizing

open DCAG.Duality CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Lemma 8.10**, by
AxiomMath's `DCAG.Duality.isDualizingComplex_upperShriek_obj`. -/
theorem lem_unit_generic_dualizing {S Z : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] (g : Z ⟶ S)
    [IsProper g] (j : CompactificationOf (Over.mk (ftsHomToBase g).left))
    (K : quasiCoherentDerivedCategory S) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((schemeShriek (ftsHomToBase g) j).obj K).obj :=
  isDualizingComplex_upperShriek_obj (ftsHomToBase g) j K hK

/-- **Lemma 8.10**, by
`DCAG.Duality.exists_isInvertible_iso_shift_restrict_upperShriek`. -/
theorem lem_unit_generic_dualizing_components {S Z : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] (hZ : IsRegular Z) (g : Z ⟶ S) [IsProper g]
    (j : CompactificationOf (Over.mk (ftsHomToBase g).left))
    (K : quasiCoherentDerivedCategory S) (hK : IsDualizingComplex K.obj)
    (Z₀ : Z.Opens) (z : Z) (hZ₀ : (Z₀ : Set Z) = connectedComponent z) :
    ∃ (L : Z₀.toScheme.Modules) (m : ℤ),
      SheafOfModules.IsInvertible Z₀.toScheme.sheaf.obj Z₀.toScheme.ringCatSheaf.property L ∧
      Nonempty ((Scheme.Modules.restrictFunctor Z₀.ι).mapDerivedCategory.obj
        ((schemeShriek (ftsHomToBase g) j).obj K).obj ≅
          ((DerivedCategory.singleFunctor Z₀.toScheme.Modules 0).obj L)⟦m⟧) :=
  exists_isInvertible_iso_shift_restrict_upperShriek hZ g j K hK Z₀ z hZ₀

end Dualizing

end

end Lan26m
