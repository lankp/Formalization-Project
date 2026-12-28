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
import FourierMukai.DirectImageLocalization.AffineBase
import FourierMukai.DirectImageLocalization.Ascent
import FourierMukai.DirectImageLocalization.AscentCriterion
import FourierMukai.DirectImageLocalization.BaseIdeal.Factorization
import FourierMukai.DirectImageLocalization.ClosedFibrePoint
import FourierMukai.DirectImageLocalization.UnitForced

/-!
# The solution of the third-tier comparator for [Lan26m]: ascent along a closed subspace

The statements of `Preprints/Full/Lan26m.lean` on proper morphisms to an affine scheme and their
closed subspaces (Section 6), proved from the library's tagged theorems.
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
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

open AlgebraicGeometry.BigFppfOver

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {V W : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]

/-- **Lemma 6.3**, by
`FourierMukai.DirectImageLocalization.isStructureUnitIso_iff_bijective_globalFunctionsOfMap`. -/
theorem lem_ascent_global (q : W ⟶ Affine.space U) (hq : IsProperHom q) :
    IsStructureUnitIso q ↔ Function.Bijective (globalFunctionsOfMap q) ∧
      ∀ i : ℤ, 0 < i → Subsingleton (structureObj W ⟶ (structureObj W)⟦i⟧) :=
  isStructureUnitIso_iff_bijective_globalFunctionsOfMap q hq

/-- **Lemma 6.4 (1)**, by
`FourierMukai.DirectImageLocalization.existsUnique_comp_specQuotientHom_eq`. -/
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
`FourierMukai.DirectImageLocalization.baseIdealSheaf_eq_bot_iff`. -/
theorem lem_ascent_factor_exists_hypothesis (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    baseIdealSheaf q J = ⊥ ↔ J ≤ RingHom.ker (globalFunctionsOfMap q) :=
  baseIdealSheaf_eq_bot_iff q J

/-- **Lemma 6.4 (2)**, by
`FourierMukai.DirectImageLocalization.isClosedImmersion_pullback_fst_and_kernelIdealSheaf_eq`. -/
theorem lem_ascent_factor_fibre (q : W ⟶ Affine.space U)
    (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) :
    IsClosedImmersion B S hS (pullback.fst q (specQuotientHom J)).hom ∧
      kernelIdealSheaf B S hS (pullback.fst q (specQuotientHom J)) = baseIdealSheaf q J ∧
      Set.range (ptsMap (pullback.fst q (specQuotientHom J))) =
        ptsMap q ⁻¹' Affine.zeroLocusPoints U J :=
  isClosedImmersion_pullback_fst_and_kernelIdealSheaf_eq q J

/-- **Lemma 6.5**, by
`FourierMukai.DirectImageLocalization.isEquivalence_quotientPushTop_of_exists_triangle`. -/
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
`FourierMukai.DirectImageLocalization.isEquivalence_quotientPushTop_of_isField`. -/
theorem lem_ascent_criterion_field (hU : IsNoetherianSpace (Affine.space U))
    (p : W ⟶ Affine.space U) (hp : IsProperHom p) (h : IsStructureUnitIso p)
    (hk : IsField Γ((toScheme B S hS).obj U, ⊤)) :
    (quotientPushTop p hU hp).IsEquivalence :=
  isEquivalence_quotientPushTop_of_isField hU p hp h hk

/-- **Theorem 6.6**, by
`FourierMukai.DirectImageLocalization.isEquivalence_quotientPushTop_of_isClosedImmersion`. -/
theorem thm_ascent [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    (hU : IsNoetherianSpace (Affine.space U)) (p : W ⟶ Affine.space U) (hp : IsProperHom p)
    (h : IsStructureUnitIso p) (J : Ideal Γ((toScheme B S hS).obj U, ⊤)) (j : V ⟶ W)
    (hj : IsClosedImmersion B S hS j.hom)
    (hI : Stacks.Sites.idealSmul (M := SheafOfModules.unit (structureRingSheaf B S hS W))
      (kernelIdealSheaf B S hS j)
      (baseIdealSheaf p (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤))) = ⊥)
    (p' : V ⟶ Affine.space (specQuotientOverSite B S hS U J))
    (hp' : p' ≫ specQuotientHom J = j ≫ p) :
    IsProperHom p' ∧ ∀ (hU' : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
      (hp'' : IsProperHom p'),
      (quotientPushTop p' hU' hp'').IsEquivalence → (quotientPushTop p hU hp).IsEquivalence :=
  isEquivalence_quotientPushTop_of_isClosedImmersion hU p hp h J j hj hI p' hp'

/-- **Lemma 6.8**, by
`FourierMukai.DirectImageLocalization.isStructureUnitIso_of_full`. -/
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
