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
import FourierMukai.DirectImageLocalization.CompositionEquivalence
import FourierMukai.Toric.Space.CutFan
import FourierMukai.Toric.Space.Refinement

/-!
# The solution of the third-tier comparator for [Lan26m]: toric schemes over an algebraic space

The statements of `Preprints/Full/Lan26m.lean` on toric schemes over an algebraic space (the last
sentence of Reminder B.1, and B.6 to B.8), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace FourierMukai.DirectImageLocalization FourierMukai.Toric
open scoped TensorProduct

universe u v

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- **Lemma B.7**, by
`FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_comp_iff`. -/
theorem lem_cd2_composition {V W : AlgebraicSpaces B S hS} {a : V ⟶ W} {b : W ⟶ X}
    (hW : IsNoetherianSpace W) (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T) (hbT : IsClosed (ptsMap b ⁻¹' T))
    (h : (quotientPush a hW ha hbT).IsEquivalence) :
    (quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).IsEquivalence ↔
      (quotientPush b hX hb hT).IsEquivalence :=
  FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_comp_iff hW hX ha hb hT hbT h

section Toric

variable {K : Type v} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
  {R : Type u} [CommRing R] (b : S ⟶ Spec (.of R))
  {M : Type u} [AddCommGroup M] [Module.Free ℤ M] [Module.Finite ℤ M]
  {Δ Δ' : Set (PointedCone K (K ⊗[ℤ] Module.Dual ℤ M))} [IsFan Δ] [IsFan Δ']

/-- **Reminder B.1**, by `FourierMukai.Toric.isNoetherianSpace_toricProduct`. -/
theorem remind_cd2_toric_noetherian (hX : IsNoetherianSpace X) :
    IsNoetherianSpace (toricProduct b Δ X) :=
  FourierMukai.Toric.isNoetherianSpace_toricProduct b hX

/-- **Lemma B.6**, by `FourierMukai.Toric.isProperHom_toricProductMap_cutFan`,
`FourierMukai.Toric.isStructureUnitIso_toricProductMap_cutFan` and
`FourierMukai.Toric.fibreDimensionLE_toricProductMap_cutFan`. -/
theorem lem_cd2_toric_step (u : M) [IsFan (cutFan Δ u)] (h : IsRefinement (cutFan Δ u) Δ)
    (hX : IsNoetherianSpace X) :
    IsNoetherianSpace (toricProduct b (cutFan Δ u) X) ∧
      ∃ hN : IsNoetherianSpace (toricProduct b Δ X),
        IsProperHom (toricProductMap b h X) ∧ IsStructureUnitIso (toricProductMap b h X) ∧
          FibreDimensionLE (toricProductMap b h X) hN.2.1 1 :=
  ⟨isNoetherianSpace_toricProduct b hX, isNoetherianSpace_toricProduct b hX,
    isProperHom_toricProductMap_cutFan b u, isStructureUnitIso_toricProductMap_cutFan b u hX.1,
    fibreDimensionLE_toricProductMap_cutFan b u hX⟩

/-- **Theorem B.8**, by `FourierMukai.Toric.isProperHom_toricProductMap`,
`FourierMukai.Toric.isStructureUnitIso_toricProductMap` and
`FourierMukai.Toric.isEquivalence_quotientPush_toricProductMap`. -/
theorem thm_cd2_toric (h : IsRefinement Δ' Δ) (hX : IsNoetherianSpace X) :
    IsNoetherianSpace (toricProduct b Δ' X) ∧
      ∃ (hN : IsNoetherianSpace (toricProduct b Δ X)) (hf : IsProperHom (toricProductMap b h X)),
        IsStructureUnitIso (toricProductMap b h X) ∧
          ∀ {Z : Set (Pts (toricProduct b Δ X))} (hZ : IsClosed Z),
            (quotientPush (toricProductMap b h X) hN hf hZ).IsEquivalence :=
  ⟨isNoetherianSpace_toricProduct b hX, isNoetherianSpace_toricProduct b hX,
    isProperHom_toricProductMap b h, isStructureUnitIso_toricProductMap b h hX,
    fun hZ ↦ isEquivalence_quotientPush_toricProductMap b h hX hZ⟩

end Toric

end

end Lan26m
