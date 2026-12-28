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
import FourierMukai.AlgebraicSpace.EtaleLocalRing.Regular
import FourierMukai.DirectImageLocalization.LocalReduction.Criterion
import FourierMukai.DirectImageLocalization.LocalReduction.EtaleChart
import FourierMukai.DirectImageLocalization.LocalReduction.FibreIndex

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
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.DirectImageLocalization
open FourierMukai.CategoricalPreliminaries FourierMukai.IntegralTransform
open FourierMukai.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] pointTopology
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  {f : Y ⟶ X} {Z : Set (Pts X)}

/-- **Theorem 5.10**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_afterCompletion`. -/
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
`FourierMukai.AlgebraicSpace.isRegularAt_iff_isRegularLocalRing_adicCompletion`. -/
theorem remind_spaces_local_regularity (hX : IsNoetherianSpace X)
    (x : GeometricPoint B S hS X.1) :
    IsRegularAt B S hS X.1 x.image ↔ IsRegularLocalRing (AdicCompletion
      (maximalIdeal (Space.etaleLocalRing B S hS X.1 x)) (Space.etaleLocalRing B S hS X.1 x)) :=
  isRegularAt_iff_isRegularLocalRing_adicCompletion hX x

/-- **Lemma 11.4**, by
`FourierMukai.DirectImageLocalization.HasEquivalenceDirectImages.hasFibreIndexOne`. -/
theorem lem_index_eq {A : Type u} [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
    {T : BigFppfOver B S hS} {g : Y ⟶ Space.yonedaSpace B S hS T}
    {s : Pts (Space.yonedaSpace B S hS T)}
    (H : HasEquivalenceDirectImages B S hS (AdicCompletion (maximalIdeal A) A))
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of A)) (hg : IsProperHom g)
    (hY : IsRegularSpace Y) (h : IsStructureUnitIso g) (hs : IsClosedPt s) :
    HasFibreIndexOne g s :=
  H.hasFibreIndexOne e hg hY h hs

/-- **Theorem 11.8**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_etaleLocalRing`. -/
theorem thm_spaces_main (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hY : IsRegularSpace Y)
    (h : IsStructureUnitIso f) (hZ : IsClosed Z)
    (H : ∀ z ∈ Z, ¬ IsRegularAt B S hS X.1 z →
      ∃ x : GeometricPoint B S hS X.1, x.image = z ∧ HasFullyFaithfulDirectImagesAt x) :
    ((quotientPush f hX hf hZ).Full ∧ (quotientPush f hX hf hZ).Faithful ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage) ∧
      ((∀ z ∈ Z, HasFibreIndexOne f z) → (quotientPush f hX hf hZ).IsEquivalence) :=
  full_and_faithful_quotientPush_of_etaleLocalRing hX hf hY h hZ H

/-- **Theorem 11.8**, "for some, equivalently every, geometric point", by
`FourierMukai.DirectImageLocalization.hasFullyFaithfulDirectImagesAt_iff_of_image_eq`. -/
theorem thm_spaces_main_geometric_points {x x' : GeometricPoint B S hS X.1}
    (h : x.image = x'.image) :
    HasFullyFaithfulDirectImagesAt x ↔ HasFullyFaithfulDirectImagesAt x' :=
  hasFullyFaithfulDirectImagesAt_iff_of_image_eq h

/-- **Theorem 11.14 (1)**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_etaleLocalRing_of_comp`. -/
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
