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
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Regular
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Criterion
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.EtaleChart
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.FibreIndex

/-!
# The solution of the third-tier comparator for [Lan26m]: reduction to complete local rings

The statements of `Preprints/Full/Lan26m.lean` which deduce that the derived direct image is a
localization from property (FF) of complete local rings (Theorem 5.10 and Section 11), proved from
the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory IsLocalRing
open DCAG DCAG.AlgebraicSpace DCAG.DirectImageLocalization
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X} {Z : Set (Pts X)}

/-- **Theorem 5.10**, by
`DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_afterCompletion`. -/
theorem thm_global_from_complete (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (hY : IsRegularSpace Y) (h : IsStructureUnitIso f) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ (U : BigFppfOver B S hS) (b : Space.yonedaSpace B S hS U ⟶ X)
        (_ : Space.IsEtale B S hS b.hom) (u : (BigFppfOver.toScheme B S hS).obj U),
        ptsMap b ((pointsEquivScheme B S hS U).symm u) = z ∧
          HasFullyFaithfulDirectImagesAfterCompletion B S hS
            (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) :=
  full_and_faithful_quotientPush_of_afterCompletion hX hf hY h hZ H

/-- **Reminder 11.1**, regularity, by
`DCAG.AlgebraicSpace.isRegularAt_iff_isRegularLocalRing_adicCompletion`. -/
theorem remind_spaces_local_regularity (hX : IsNoetherianSpace X)
    (x : GeometricPoint B S hS X.1) :
    IsRegularAt B S hS X.1 x.image ↔ IsRegularLocalRing (AdicCompletion
      (maximalIdeal (Space.etaleLocalRing B S hS X.1 x)) (Space.etaleLocalRing B S hS X.1 x)) :=
  isRegularAt_iff_isRegularLocalRing_adicCompletion hX x

/-- **Lemma 11.4**, by
`DCAG.DirectImageLocalization.HasEquivalenceDirectImages.hasFibreIndexOne`. -/
theorem lem_index_eq {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {T : BigFppfOver B S hS} {g : Y ⟶ Space.yonedaSpace B S hS T}
    {s : Pts (Space.yonedaSpace B S hS T)}
    (H : HasEquivalenceDirectImages B S hS (AdicCompletion (maximalIdeal A) A))
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of A)) (hg : IsProperHom g)
    (hY : IsRegularSpace Y) (h : IsStructureUnitIso g) (hs : IsClosedPt s) :
    HasFibreIndexOne g s :=
  H.hasFibreIndexOne e hg hY h hs

/-- **Theorem 11.8**, by
`DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_etaleLocalRing`. -/
theorem thm_spaces_main (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hY : IsRegularSpace Y)
    (h : IsStructureUnitIso f) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ x : GeometricPoint B S hS X.1, x.image = z ∧ HasFullyFaithfulDirectImagesAt x) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) :=
  full_and_faithful_quotientPush_of_etaleLocalRing hX hf hY h hZ H

/-- **Theorem 11.8**, "for some, equivalently every, geometric point", by
`DCAG.DirectImageLocalization.hasFullyFaithfulDirectImagesAt_iff_of_image_eq`. -/
theorem thm_spaces_main_geometric_points {x x' : GeometricPoint B S hS X.1}
    (h : x.image = x'.image) :
    HasFullyFaithfulDirectImagesAt x ↔ HasFullyFaithfulDirectImagesAt x' :=
  hasFullyFaithfulDirectImagesAt_iff_of_image_eq h

/-- **Theorem 11.14 (1)**, by
`DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_etaleLocalRing_of_comp`. -/
theorem thm_spaces_singular_ff (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {Y' : AlgebraicSpaces B S hS} {g : Y' ⟶ Y} (hg : IsProperHom g)
    (hY' : IsRegularSpace Y') (hg' : IsStructureUnitIso g) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ x : GeometricPoint B S hS X.1, x.image = z ∧ HasFullyFaithfulDirectImagesAt x) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) :=
  full_and_faithful_quotientPush_of_etaleLocalRing_of_comp hX hf h hg hY' hg' hZ H

end

end Lan26m
