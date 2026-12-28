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
import FourierMukai.DirectImageLocalization.StructureUnitPermanence
import FourierMukai.Perfectness.RegularPullback

/-!
# The solution of the third-tier comparator for [Lan26m]: birational morphisms

The statements of `Preprints/Full/Lan26m.lean` on birational morphisms, the permanence of
the condition on the unit and pullbacks from regular spaces (Section 8), proved from the library's
tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.DirectImageLocalization
open FourierMukai.CategoricalPreliminaries FourierMukai.IntegralTransform
open FourierMukai.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

section BirationalMorphisms

variable {Z X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X} {c : X' ⟶ X} {f' : Y' ⟶ X'} {c' : Y' ⟶ Y}
  {T V : BigFppfOver B S hS}

/-- **Lemma 8.9 (1)**, by
`FourierMukai.DirectImageLocalization.IsStructureUnitIso.comp_iff`. -/
theorem lem_unit_permanence_composite {b : Z ⟶ Y} (hb : IsStructureUnitIso b) (f : Y ⟶ X) :
    IsStructureUnitIso (b ≫ f) ↔ IsStructureUnitIso f :=
  hb.comp_iff f

/-- **Lemma 8.9 (2)**, by
`FourierMukai.DirectImageLocalization.IsStructureUnitIso.of_isPullback`. -/
theorem lem_unit_permanence_flat (sq : IsPullback c' f' f c) (hf : IsProperHom f)
    (hc : IsFlatHom c) (h : IsStructureUnitIso f) : IsStructureUnitIso f' :=
  h.of_isPullback sq hf hc

/-- **Lemma 8.9 (2)**, by
`FourierMukai.DirectImageLocalization.isStructureUnitIso_iff_of_isPullback_of_isSurjective`. -/
theorem lem_unit_permanence_flat_converses (sq : IsPullback c' f' f c)
    (hf : IsProperHom f) (hc : IsFlatHom c) (hs : Space.IsSurjective B S hS c.hom) :
    IsStructureUnitIso f' ↔ IsStructureUnitIso f :=
  isStructureUnitIso_iff_of_isPullback_of_isSurjective sq hf hc hs

/-- **Lemma 8.9 (3)**, by
`FourierMukai.DirectImageLocalization.isStructureUnitIso_iff_forall_stalkHom`. -/
theorem lem_unit_permanence_points {T : BigFppfOver B S hS}
    (f : Y ⟶ Space.yonedaSpace B S hS T) (hf : IsProperHom f) :
    IsStructureUnitIso f ↔ ∀ p : (BigFppfOver.toScheme B S hS).obj T,
      IsStructureUnitIso (pullback.snd f (stalkHom T p)) :=
  isStructureUnitIso_iff_forall_stalkHom f hf

/-- **Lemma 8.9 (4)**, by
`FourierMukai.DirectImageLocalization.IsStructureUnitIso.isIntegral_and_isIntegrallyClosed`. -/
theorem lem_unit_permanence_normal (h : V ⟶ T)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsLocalRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsNormal ((BigFppfOver.toScheme B S hS).obj V)]
    (hu : IsStructureUnitIso (schemeSpaceMap h)) :
    IsIntegral ((BigFppfOver.toScheme B S hS).obj V) ∧
      IsDomain Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) ∧
      IsIntegrallyClosed Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
  hu.isIntegral_and_isIntegrallyClosed h

/-- **Lemma 8.13**, by
`FourierMukai.AlgebraicSpace.dbCohSupported_pull_of_isRegularSpace`. -/
theorem lem_spaces_pullback_regular {V W : AlgebraicSpaces B S hS} (a : V ⟶ W)
    (hW : IsNoetherianSpace W)
    (hV : IsNoetherianSpace V) (hreg : IsRegularSpace W) {T : Set (Pts W)} {E : D B S hS W}
    (hE : DbCohSupported W T E) : DbCohSupported V (ptsMap a ⁻¹' T) ((pull a).obj E) :=
  dbCohSupported_pull_of_isRegularSpace a hW hV hreg hE

end BirationalMorphisms

end

end Lan26m
