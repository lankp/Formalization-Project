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
import SchemeTheory.MorphismsOfSchemes.KummerCover.Basic
import SchemeTheory.MorphismsOfSchemes.KummerCover.Chart
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Normal
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Regular

/-!
# The solution of the third-tier comparator for [Lan26m]: Kummer covers

The statements of `preprints/Full/Lan26m.lean` on Kummer covers (Lemmas 9.20 and 9.37 (1)),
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

/-! ### Section 9: charts of cyclic covers -/

section CyclicChart

open CategoryTheory Limits TopologicalSpace Order AlgebraicGeometry AlgebraicGeometry.Scheme

variable {Y : Scheme.{u}} [IsIntegral Y] {w : ℕ} [NeZero w]

/-- **Lemma 9.37 (1)**, by `exists_isFinite_surjective_kummerCover_eq`. -/
theorem lem_vanishing_quotient_rational_chart [AlgebraicGeometry.IsNoetherian Y] (hY : IsRegular Y)
    (hw : IsUnit (w : Γ(Y, ⊤))) {ζ : Γ(Y, ⊤)} (hζ : IsPrimitiveRoot ζ w) {T : Set Y}
    (hT : ∀ t ∈ T, coheight t = 1) {Z : Closeds Y} (hZ : (Z : Set Y) = ⋃ t ∈ T, closure {t})
    (hD : HasStrictNormalCrossingsSupport Z) {z : Γ(Y, ⊤)} (hz : z ≠ 0)
    (hzZ : ∀ x, coheight x = 1 → Y.ord (Y.germToFunctionField ⊤ z) x ≠ 0 → x ∈ Z) (y : Y) :
    ∃ Y₁ : Y.affineOpens, y ∈ Y₁.1 ∧ ∃ (a : {t : Y // t ∈ T ∧ t ∈ Y₁.1} → Γ(Y, Y₁))
      (u : Γ(Y, Y₁)ˣ),
      (∀ (p : Ideal Γ(Y, Y₁)) [p.IsPrime],
        IsPartOfRegularParametersAt (Option.elim · (u : Γ(Y, Y₁)) a) p) ∧
      (∀ t, (Y₁.1 : Set Y) \ Y.basicOpen (a t) = closure {t.1} ∩ Y₁.1) ∧
      ∃ υ : Spec (.of (KummerAlgebra (Option.elim · (u : Γ(Y, Y₁)) a) w)) ⟶
          pullback (fromNormalizationIn (CommRingCat.ofHom
            (AdjoinRoot.of (Polynomial.X ^ w -
              Polynomial.C (Y.germToFunctionField ⊤ z))))) Y₁.1.ι,
        IsFinite υ ∧ Surjective υ ∧ υ ≫ pullback.snd _ _ =
          kummerCover (Option.elim · (u : Γ(Y, Y₁)) a) w ≫ Y₁.2.isoSpec.inv :=
  exists_isFinite_surjective_kummerCover_eq hY hw hζ hT hZ hD hz hzZ y

end CyclicChart

end

end Lan26m
