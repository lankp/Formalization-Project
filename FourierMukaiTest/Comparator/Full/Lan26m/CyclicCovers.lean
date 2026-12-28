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
import FourierMukai.ForMathlib.FieldTheory.KummerExtension.Invariants
import FourierMukai.ForStacks.AlgebraicGeometry.CyclicCover.Invariants

/-!
# The solution of the third-tier comparator for [Lan26m]: invariants of cyclic covers

The statements of `Preprints/Full/Lan26m.lean` on invariants of cyclic covers
(Lemma 9.36),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe w u

/-! ### Section 9: invariants of cyclic covers -/

section CyclicCovers

section

variable {K : Type u} [Field K] {w : ℕ} {x : K} (hw : w ≠ 0) (hx : x ≠ 0) (B : Type u) [CommRing B]
  [Algebra B K] (a : ℤ)

/-- **Lemma 9.36**, by `AdjoinRoot.autAdjoinRootXPowSubC_mem_cyclicModule`. -/
theorem lem_vanishing_invariants_stable (θ : rootsOfUnity w K)
    {f : AdjoinRoot (Polynomial.X ^ w - Polynomial.C x)}
    (hf : f ∈ AdjoinRoot.cyclicModule B hw hx a) :
    autAdjoinRootXPowSubC w x θ f ∈ AdjoinRoot.cyclicModule B hw hx a :=
  AdjoinRoot.autAdjoinRootXPowSubC_mem_cyclicModule hw hx B a θ hf

/-- **Lemma 9.36**, by `AdjoinRoot.mem_cyclicModule_and_forall_autAdjoinRootXPowSubC_eq_iff`. -/
theorem lem_vanishing_invariants {ζ : Kˣ} (hζ : IsPrimitiveRoot ζ w)
    (f : AdjoinRoot (Polynomial.X ^ w - Polynomial.C x)) :
    (f ∈ AdjoinRoot.cyclicModule B hw hx a ∧ ∀ θ, autAdjoinRootXPowSubC w x θ f = f) ↔
      f ∈ AdjoinRoot.cyclicModule B hw hx a ∧ ∃ k, algebraMap K _ k = f :=
  AdjoinRoot.mem_cyclicModule_and_forall_autAdjoinRootXPowSubC_eq_iff hw hx B a hζ f

end

/-- **Lemma 9.36**, by `AlgebraicGeometry.algebraMap_mem_cyclicModule_iff_isDivisorSection`. -/
theorem lem_vanishing_invariants_sections {B : CommRingCat.{u}} [IsDomain B] [IsNormal (Spec B)]
    [IsLocallyNoetherian (Spec B)] {w : ℕ} {x : (Spec B).functionField} (hw : w ≠ 0) (hx : x ≠ 0)
    (a : ℤ) (k : (Spec B).functionField) :
    algebraMap (Spec B).functionField (AdjoinRoot (Polynomial.X ^ w - Polynomial.C x)) k ∈
        AdjoinRoot.cyclicModule B hw hx a ↔
      IsDivisorSection (-AlgebraicCycle.roundUp
        (((principalCycle ((Spec B).genericFunctionsEquiv.symm x)).toRat.mapRange
          ((1 / w : ℚ) * ·) (mul_zero _)).mapRange ((a : ℚ) * ·) (mul_zero _))) ⊤
            ((Spec B).genericFunctionsEquiv.symm k) := by
  have := IsLocalization.algHom_subsingleton (S := (Spec B).functionField)
    (P := (Spec B).functionField) (nonZeroDivisors B)
  have e : specGenericFunctionsEquiv B (Spec B).functionField =
      (Spec B).genericFunctionsEquiv.symm := RingEquiv.ext fun z ↦
    congrArg (Spec B).genericFunctionsEquiv.symm (DFunLike.congr_fun (Subsingleton.elim
      (IsLocalization.algEquiv (nonZeroDivisors B) (Spec B).functionField
        (Spec B).functionField).toAlgHom (AlgHom.id B _)) z)
  rw [← e]
  exact algebraMap_mem_cyclicModule_iff_isDivisorSection hw hx a k

end CyclicCovers

end

end Lan26m
