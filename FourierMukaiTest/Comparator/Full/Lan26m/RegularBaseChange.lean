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
import FourierMukai.AlgebraicSpace.Birational.SchemeBaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.RegularBaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.RegularPullback
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.RegularNormal

/-!
# The solution of the third-tier comparator for [Lan26m]: regular base change

The statements of `Preprints/Full/Lan26m.lean` on canonical divisors and regular base change
(Lemmas 9.31 and 9.32), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Section 9: regular base change -/

section RegularBaseChange

open CategoryTheory.Limits Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- **Lemma 9.31 (1)**, by `AlgebraicGeometry.Scheme.Hom.IsRegular.isNormal_source`. -/
theorem lem_vanishing_canonical_base_change_base_normal {W W' : Scheme.{u}} [IsLocallyNoetherian W']
    [IsLocallyNoetherian W] [IsNormal W] {p : W' ⟶ W} (hp : p.IsRegular) : IsNormal W' :=
  hp.isNormal_source

/-- **Lemma 9.31 (1)**, by `AlgebraicGeometry.RationalSection.divisor_pullback`. -/
theorem lem_vanishing_canonical_base_change_base {W W' : Scheme.{u}} [IsNormal W]
    [IsLocallyNoetherian W] [IsNormal W'] [IsLocallyNoetherian W'] {p : W' ⟶ W} [Flat p]
    (hp : p.IsRegular) {ω : quasiCoherentDerivedCategory W} (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) (s : RationalSection ω.obj) :
    (s.pullback p).divisor hω' = (s.divisor hω).regularPullback hp :=
  s.divisor_pullback hp hω hω'

variable {W W' Y Y' : Scheme.{u}} [IsNoetherian W] [IsNoetherian W'] {p : W' ⟶ W} {p' : Y' ⟶ Y}
  {h' : Y' ⟶ W'} {h : Y ⟶ W}

/-- **Lemma 9.31 (2)**, by
`AlgebraicGeometry.isRegular_and_isProper_and_isBirational_of_isPullback`. -/
theorem lem_vanishing_canonical_base_change_model_regular [IsProper h] (hp : p.IsRegular)
    (sq : IsPullback p' h' h p) (hh : IsBirational h) (hY : AlgebraicGeometry.IsRegular Y) :
    AlgebraicGeometry.IsRegular Y' ∧ IsProper h' ∧ IsBirational h' :=
  isRegular_and_isProper_and_isBirational_of_isPullback hp sq hh hY

/-- **Lemma 9.32**, by `AlgebraicGeometry.Scheme.Hom.IsRegular.isNormal_source`. -/
theorem lem_vanishing_klt_base_change_normal [IsNormal W] (hp : p.IsRegular) : IsNormal W' :=
  hp.isNormal_source

variable [IsNormal W] [IsNormal W'] {ω : quasiCoherentDerivedCategory W}

/-- **Lemma 9.31 (2)**, by `AlgebraicGeometry.canonicalDivisor_pullback_eq_regularPullback`. -/
theorem lem_vanishing_canonical_base_change_model [IsNoetherian Y] [IsNoetherian Y'] [IsNormal Y]
    [IsNormal Y'] [Flat p] [IsProper h] [IsProper h'] (hp : p.IsRegular)
    (sq : IsPullback p' h' h p) (hh : IsBirational h) (hh' : IsBirational h')
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) :
    ∃ hp' : p'.IsRegular, canonicalDivisor h' hh' hω' (s.pullback p) =
      (canonicalDivisor h hh hω s).regularPullback hp' :=
  ⟨_, canonicalDivisor_pullback_eq_regularPullback hp sq hh hh' hω hω' s⟩

/-- **Lemma 9.32**, by `AlgebraicGeometry.logCanonicalDivisor_regularPullback`. -/
theorem lem_vanishing_klt_base_change_canonical_divisor [Flat p] (hp : p.IsRegular)
    (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj)
    (s : RationalSection ω.obj) (Δ : AlgebraicCycle W ℚ) :
    logCanonicalDivisor hω' (s.pullback p) (Δ.regularPullback hp) =
      (logCanonicalDivisor hω s Δ).regularPullback hp :=
  logCanonicalDivisor_regularPullback hp hω hω' s Δ

end RegularBaseChange


end

end Lan26m
