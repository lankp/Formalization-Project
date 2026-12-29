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
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AffineBase
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Ascent
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AscentCriterion
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Factorization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ClosedFibrePoint
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.UnitForced

/-!
# The solution of the third-tier comparator for [Lan26m]: ascent along a closed subspace

The statements of `Preprints/Full/Lan26m.lean` on proper morphisms to an affine scheme and their
closed subspaces (Section 6), proved from the library's tagged theorems.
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
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

open AlgebraicGeometry.BigFppfOver

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {V W : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

/-- **Lemma 6.3**, by
`DCAG.DirectImageLocalization.isStructureUnitIso_iff_bijective_globalFunctionsOfMap`. -/
theorem lem_ascent_global (q : W ⟶ Affine.space U) (hq : IsProperHom q) :
    IsStructureUnitIso q ↔ Function.Bijective (globalFunctionsOfMap q) ∧
      ∀ i : ℤ, 0 < i → Subsingleton (structureObj W ⟶ (structureObj W)⟦i⟧) :=
  isStructureUnitIso_iff_bijective_globalFunctionsOfMap q hq

/-- **Lemma 6.4 (1)**, by
`DCAG.DirectImageLocalization.existsUnique_comp_specQuotientHom_eq`. -/
theorem lem_ascent_factor_exists (q : W ⟶ Affine.space U) (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
    (hJ : J ≤ RingHom.ker (globalFunctionsOfMap q)) :
    (∃! q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J), q' ≫ specQuotientHom J = q) ∧
      ∀ q' : W ⟶ Affine.space (specQuotientOverSite B S hS U J), q' ≫ specQuotientHom J = q →
        (IsProperHom q → IsProperHom q') ∧
          ∀ T : Set (Pts (Affine.space (specQuotientOverSite B S hS U J))),
            ptsMap q' ⁻¹' T = ptsMap q ⁻¹' (ptsMap (specQuotientHom J) '' T) :=
  existsUnique_comp_specQuotientHom_eq q J hJ

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- **Lemma 6.4 (1)**, by
`DCAG.DirectImageLocalization.baseIdealSheaf_eq_bot_iff`. -/
theorem lem_ascent_factor_exists_hypothesis (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    baseIdealSheaf q J = ⊥ ↔ J ≤ RingHom.ker (globalFunctionsOfMap q) :=
  baseIdealSheaf_eq_bot_iff q J

/-- **Lemma 6.4 (2)**, by
`DCAG.DirectImageLocalization.isClosedImmersion_pullback_fst_and_kernelIdealSheaf_eq`. -/
theorem lem_ascent_factor_fibre (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    IsClosedImmersion B S hS (pullback.fst q (specQuotientHom J)).hom ∧
      kernelIdealSheaf B S hS (pullback.fst q (specQuotientHom J)) = baseIdealSheaf q J ∧
      Set.range (ptsMap (pullback.fst q (specQuotientHom J))) =
        ptsMap q ⁻¹' Affine.zeroLocusPoints U J :=
  isClosedImmersion_pullback_fst_and_kernelIdealSheaf_eq q J

/-- **Lemma 6.5**, by
`DCAG.DirectImageLocalization.isEquivalence_quotientPushTop_of_exists_triangle`. -/
theorem lem_ascent_criterion (hU : IsNoetherianSpace (Affine.space U)) (p : W ⟶ Affine.space U)
    (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (H : ∀ N : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)),
      DerivedCategoryB.derivedCategoryBBounded
        (fun M : ModuleCat.{u} _ ↦ Module.Finite Γ((toScheme B S hS).obj U, ⊤) M) N →
      ∀ m : ℤ, ∃ n : ℤ, m ≤ n ∧
        ∃ (M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))
          (A : CochainComplex (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ℤ),
          (∃ a b : ℤ, A.IsStrictlyGE a ∧ A.IsStrictlyLE b) ∧
          (∀ i, Module.Finite Γ((toScheme B S hS).obj U, ⊤) (A.X i) ∧
            Module.Free Γ((toScheme B S hS).obj U, ⊤) (A.X i)) ∧
          ∃ (c : ((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧ ⟶ DerivedCategory.Q.obj A)
            (a : DerivedCategory.Q.obj A ⟶ N)
            (b : N ⟶ (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧)⟦(1 : ℤ)⟧),
            Triangle.mk c a b ∈ distTriang _ ∧
            ∃ (G : D B S hS W) (_ : DbCoh W G)
              (t : (pullAffine p).obj (((DerivedCategory.singleFunctor _ 0).obj M)⟦n⟧) ⟶ G)
              (cZ : G ⟶ (pullAffine p).obj (DerivedCategory.Q.obj A)),
              t ≫ cZ = (pullAffine p).map c ∧
              IsIso ((push p).map t) ∧
              cZ ≫ (pullAffine p).map a ≫
                (DerivedCategory.TStructure.t.truncGEπ (-n)).app ((pullAffine p).obj N) = 0) :
    (quotientPushTop p hU hp).IsEquivalence :=
  isEquivalence_quotientPushTop_of_exists_triangle hU p hp h H

/-- **Lemma 6.5**, by
`DCAG.DirectImageLocalization.isEquivalence_quotientPushTop_of_isField`. -/
theorem lem_ascent_criterion_field (hU : IsNoetherianSpace (Affine.space U))
    (p : W ⟶ Affine.space U) (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (hk : IsField Γ((toScheme B S hS).obj U, ⊤)) :
    (quotientPushTop p hU hp).IsEquivalence :=
  isEquivalence_quotientPushTop_of_isField hU p hp h hk

/-- **Theorem 6.6**, by
`DCAG.DirectImageLocalization.isEquivalence_quotientPushTop_of_isClosedImmersion`. -/
theorem thm_ascent [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (p : W ⟶ Affine.space U) (hp : IsProperHom p)
    (h : IsStructureUnitIso p) (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) (j : V ⟶ W)
    (hj : IsClosedImmersion B S hS j.hom)
    (hI : DCAG.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS W))
      (kernelIdealSheaf B S hS j)
      (baseIdealSheaf p (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) = ⊥)
    (p' : V ⟶ Affine.space (specQuotientOverSite B S hS U J))
    (hp' : p' ≫ specQuotientHom J = j ≫ p) :
    IsProperHom p' ∧ ∀ (hU' : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
      (hp'' : IsProperHom p'),
      (quotientPushTop p' hU' hp'').IsEquivalence → (quotientPushTop p hU hp).IsEquivalence :=
  isEquivalence_quotientPushTop_of_isClosedImmersion hU p hp h J j hj hI p' hp'

/-- **Lemma 6.8**, by
`DCAG.DirectImageLocalization.isStructureUnitIso_of_full`. -/
theorem lem_unit_forced [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (q : W ⟶ Affine.space U) (hq : IsProperHom q)
    [Nonempty (Pts W)] {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    (h : (quotientPushTop q hU hq).Full ∨ (quotientPush q hU hq hx).Full) :
    IsStructureUnitIso q :=
  have key : ∀ (T : Set (Pts (Affine.space U))) (hT : @IsClosed _ (pointTopology B S hS _) T),
      {x} = T → (quotientPush q hU hq hx).Full → (quotientPush q hU hq hT).Full := by
    rintro _ _ rfl h
    exact h
  isStructureUnitIso_of_full hU q hq
    (h.imp_right (key _ _ (singleton_eq_zeroLocusPoints_maximalIdeal hx)))

end

end Lan26m
