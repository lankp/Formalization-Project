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
import FourierMukai.ForStacks.AlgebraicGeometry.KummerCover.Basic
import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Normal
import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Regular

/-!
# The solution of the third-tier comparator for [Lan26m]: Kummer covers

The statements of `Preprints/Full/Lan26m.lean` on Kummer covers (Lemma 9.20),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe w u

/-! ### Section 9: Kummer covers -/

section KummerCovers

open TensorProduct IsLocalRing

variable {B ι : Type u} [CommRing B] (a : ι → B) (w : ℕ)

/-- **Lemma 9.20 (1)**, by `KummerAlgebra.free_and_finite`. -/
theorem lem_vanishing_kummer_regular_free [Finite ι] [NeZero w] :
    Module.Free B (KummerAlgebra a w) ∧ Module.Finite B (KummerAlgebra a w) :=
  KummerAlgebra.free_and_finite a w

/-- **Lemma 9.20 (1)**, by `KummerAlgebra.isRegularRing`. -/
theorem lem_vanishing_kummer_regular [Finite ι] [NeZero w] [IsRegularRing B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B)) :
    IsRegularRing (KummerAlgebra a w) :=
  KummerAlgebra.isRegularRing a w ha hw

/-- **Lemma 9.20 (1) (a)**, by `KummerAlgebra.root_mem_iff`. -/
theorem lem_vanishing_kummer_regular_vanishing [NeZero w] (q : Ideal (KummerAlgebra a w))
    [q.IsPrime] (i : ι) :
    KummerAlgebra.root a w i ∈ q ↔ a i ∈ q.comap (algebraMap B _) :=
  KummerAlgebra.root_mem_iff a w q i

/-- **Lemma 9.20 (1) (b)**, by `KummerAlgebra.isPartOfRegularParametersAt_root`. -/
theorem lem_vanishing_kummer_regular_parameters [Finite ι] [NeZero w] [IsRegularRing B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B))
    (q : Ideal (KummerAlgebra a w)) [q.IsPrime] :
    IsPartOfRegularParametersAt (KummerAlgebra.root a w) q :=
  KummerAlgebra.isPartOfRegularParametersAt_root a w ha hw q

/-- **Lemma 9.20 (1) (c)**, by `KummerAlgebra.isRegularSystemOfParameters_of_forall_notMem`. -/
theorem lem_vanishing_kummer_regular_parameters_of_base [Finite ι] [NeZero w] [IsNoetherianRing B]
    (p : Ideal B) [p.IsPrime] (q : Ideal (KummerAlgebra a w)) [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower B (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsRegularLocalRing (Localization.AtPrime p)] (hw : IsUnit (w : B)) (hp : ∀ i, a i ∉ p) {n : ℕ}
    {y : Fin n → maximalIdeal (Localization.AtPrime p)} (hy : IsRegularSystemOfParameters y)
    {y' : Fin n → maximalIdeal (Localization.AtPrime q)}
    (h : ∀ i, (y' i : Localization.AtPrime q) =
      algebraMap (Localization.AtPrime p) (Localization.AtPrime q) (y i)) :
    IsRegularSystemOfParameters y' :=
  KummerAlgebra.isRegularSystemOfParameters_of_forall_notMem a w p q hw hp hy h

/-- **Lemma 9.20 (1)**, by `AlgebraicGeometry.hasStrictNormalCrossingsSupport_zeroLocus_root`. -/
theorem lem_vanishing_kummer_regular_normal_crossings [Fintype ι] [NeZero w] [IsRegularRing B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B)) :
    HasStrictNormalCrossingsSupport (Y := Spec (.of (KummerAlgebra a w)))
      ⟨PrimeSpectrum.zeroLocus {∏ i, KummerAlgebra.root a w i},
        PrimeSpectrum.isClosed_zeroLocus _⟩ :=
  hasStrictNormalCrossingsSupport_zeroLocus_root a w ha hw

/-- **Lemma 9.20 (2)**, by `KummerAlgebra.isReduced_tensorProduct` and
`KummerAlgebra.isIntegralClosure`. -/
theorem lem_vanishing_kummer_normalization [Finite ι] [NeZero w] [IsRegularRing B] [IsDomain B]
    (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B))
    (K : Type u) [Field K] [Algebra B K] [IsFractionRing B K] :
    letI : Algebra (KummerAlgebra a w) (K ⊗[B] KummerAlgebra a w) :=
      Algebra.TensorProduct.rightAlgebra
    IsReduced (K ⊗[B] KummerAlgebra a w) ∧ Module.Finite K (K ⊗[B] KummerAlgebra a w) ∧
      IsIntegralClosure (KummerAlgebra a w) B (K ⊗[B] KummerAlgebra a w) :=
  have := (KummerAlgebra.free_and_finite a w).2
  ⟨KummerAlgebra.isReduced_tensorProduct a w ha hw K, inferInstance,
    KummerAlgebra.isIntegralClosure a w ha hw K⟩

variable [Finite ι] [NeZero w]

/-- **Lemma 9.20 (3)**, by `AlgebraicGeometry.coheight_kummerCover`. -/
theorem lem_vanishing_kummer_ramification_images (x : Spec (.of (KummerAlgebra a w))) :
    coheight (kummerCover a w x) = coheight x :=
  coheight_kummerCover a w x

variable [IsRegularRing B]
  (ha : ∀ (p : Ideal B) [p.IsPrime], IsPartOfRegularParametersAt a p) (hw : IsUnit (w : B))

include ha hw

/-- **Lemma 9.20 (3)**, by `AlgebraicGeometry.ramificationIndex_kummerCover_of_mem`. -/
theorem lem_vanishing_kummer_ramification {x : Spec (.of (KummerAlgebra a w))}
    (hx : coheight x = 1) {i : ι} (hi : a i ∈ (kummerCover a w x).asIdeal) :
    (kummerCover a w).ramificationIndex x = w :=
  ramificationIndex_kummerCover_of_mem a w ha hw hx hi

/-- **Lemma 9.20 (3)**, by `AlgebraicGeometry.ramificationIndex_kummerCover_of_notMem`. -/
theorem lem_vanishing_kummer_ramification_unramified {x : Spec (.of (KummerAlgebra a w))}
    (hx : coheight x = 1) (hi : ∀ i, a i ∉ (kummerCover a w x).asIdeal) :
    (kummerCover a w).ramificationIndex x = 1 :=
  ramificationIndex_kummerCover_of_notMem a w ha hw hx hi

end KummerCovers

end

end Lan26m
