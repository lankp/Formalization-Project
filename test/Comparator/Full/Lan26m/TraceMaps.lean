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
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Dualizing
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Finite

/-!
# The solution of the third-tier comparator for [Lan26m]: trace maps

The statements of `Preprints/Full/Lan26m.lean` on trace maps (Reminder 9.7 (2) and Lemma 9.8),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Section 9: trace maps -/

section FiniteTrace

open DCAG.Duality DCAG.AlgebraicGeometry.DerivedAffinePushforward

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- **Reminder 9.7 (2)**, by `DCAG.Duality.exists_iso_derivedHomSheaf_qcqsTrace`. -/
theorem remind_vanishing_dualizing_trace_finite {Y W : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian W] (g : Y ⟶ W) [IsFinite g]
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    ∃ e : (derivedPushforwardOverRing.{u} g).obj ((properShriek g).obj M).obj ≅
        (pushforwardRingModelEquiv g).functor.obj
          ((derivedHomSheaf g).obj ((structureSheafModelEquiv W).inverse.obj M.obj)),
      ((qcqsTrace g).app M).hom =
        (derivedPushforwardOverRingCompRestrictScalarsIso.{u} g).hom.app
            ((properShriek g).obj M).obj ≫
          (scalarRestriction g).mapDerivedCategory.map e.hom ≫
            (scalarRestrictionAdjunctionLS g).counit.app M.obj :=
  have : PseudoCoherent g := (pseudoCoherent_iff_locallyOfFiniteType g).2 inferInstance
  exists_iso_derivedHomSheaf_qcqsTrace g M hM

end FiniteTrace

section TraceMaps

open DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- **Reminder 9.7 (2)**, by `DCAG.Duality.bijective_pushforwardQCoh_map_comp_qcqsTrace`. -/
theorem remind_vanishing_dualizing_trace {Y W : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] [CompactSpace W] [QuasiSeparatedSpace W] (g : Y ⟶ W)
    (L : quasiCoherentDerivedCategory Y) (M : quasiCoherentDerivedCategory W) :
    Function.Bijective fun φ : L ⟶ (properShriek g).obj M ↦
      (pushforwardQCoh g).map φ ≫ (qcqsTrace g).app M :=
  bijective_pushforwardQCoh_map_comp_qcqsTrace g L M

/-- **Reminder 9.7 (2)**, by `DCAG.Duality.nonempty_upperShriek_iso_properShriek`. -/
theorem remind_vanishing_dualizing_trace_restriction {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] {Y W : FTS S} (g : Y ⟶ W) [IsProper g.left]
    (j : CompactificationOf (Over.mk g.left)) :
    Nonempty (pushforwardQCoh g.left ⊣ properShriek g.left) ∧
      Nonempty (compactificationUpperShriek g j ≅
        (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W.left ⥤ _) ⋙
          properShriek g.left) :=
  ⟨⟨twistedInverseImageAdjunction g.left _⟩, nonempty_upperShriek_iso_properShriek g j⟩

/-- **Lemma 9.8 (1)**, by `DCAG.Duality.existsUnique_iso_qcqsTrace_comp`. -/
theorem lem_vanishing_trace_composition {Y' Y W : Scheme.{u}} [CompactSpace Y']
    [QuasiSeparatedSpace Y'] [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace W]
    [QuasiSeparatedSpace W] (g : Y' ⟶ Y) (h : Y ⟶ W) (M : quasiCoherentDerivedCategory W) :
    ∃! ψ : (properShriek (g ≫ h)).obj M ≅ (properShriek g).obj ((properShriek h).obj M),
      (qcqsTrace (g ≫ h)).app M = (pushforwardQCoh (g ≫ h)).map ψ.hom ≫
        (pushforwardQCohComp g h).inv.app _ ≫
          (pushforwardQCoh h).map ((qcqsTrace g).app ((properShriek h).obj M)) ≫
            (qcqsTrace h).app M :=
  existsUnique_iso_qcqsTrace_comp g h M

/-- **Lemma 9.8 (2)**, by `DCAG.Duality.exists_iso_pullbackQCoh_map_qcqsTrace`. -/
theorem lem_vanishing_trace_flat {W W' Y Y' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian W'] [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian Y'] {p' : Y' ⟶ Y} {h' : Y' ⟶ W'} {h : Y ⟶ W} {p : W' ⟶ W}
    [IsProper h] [Flat p] (sq : IsPullback p' h' h p) (M : quasiCoherentDerivedCategory W)
    (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    ∃ α : (pullbackQCoh p').obj ((properShriek h).obj M) ≅
        (properShriek h').obj ((pullbackQCoh p).obj M),
      (pullbackQCoh p).map ((qcqsTrace h).app M) =
        baseChangeQCoh sq ((properShriek h).obj M) ≫ (pushforwardQCoh h').map α.hom ≫
          (qcqsTrace h').app ((pullbackQCoh p).obj M) :=
  exists_iso_pullbackQCoh_map_qcqsTrace sq M hM

/-- **Lemma 9.8 (3)**, by `DCAG.Duality.isIso_pullbackQCoh_map_qcqsTrace`. -/
theorem lem_vanishing_trace_iso {W Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian Y] (h : Y ⟶ W) [IsProper h] (W₁ : W.Opens) [IsIso (h ∣_ W₁)]
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    IsIso ((pullbackQCoh W₁.ι).map ((qcqsTrace h).app M)) :=
  isIso_pullbackQCoh_map_qcqsTrace h W₁ M hM

end TraceMaps

end

end Lan26m
