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
import FourierMukai.AlgebraicSpace.Birational.FunctionField
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Regular
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Ample
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.SupportInFiber
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.DivisorPushforward

/-!
# The solution of the third-tier comparator for [Lan26m]: klt models

The statements of `Preprints/Full/Lan26m.lean` on models and their divisors (Section 10), proved
from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Remark 10.6: rational linear equivalence, ampleness and degrees -/

section Divisors

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- **Remark 10.6**, by
`AlgebraicGeometry.IsRatLinearlyEquivalent.ratCartierPullback`. -/
theorem rem_klt_models_divisors_pullbacks [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (hh : IsMaximallyDominating h) {D D' : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) (hD' : IsRatCartier D') (hDD' : IsRatLinearlyEquivalent D D') :
    IsRatLinearlyEquivalent (AlgebraicGeometry.ratCartierPullback h hh hD)
      (AlgebraicGeometry.ratCartierPullback h hh hD') :=
  hDD'.ratCartierPullback h hh hD hD'

/-- **Remark 10.6**, by
`AlgebraicGeometry.IsRatCartier.isRatLinearlyEquivalent_zero`. -/
theorem rem_klt_models_divisors_base {R : CommRingCat.{u}} [IsLocalRing R]
    [IsNormal (Spec R)] [IsLocallyNoetherian (Spec R)] {D : AlgebraicCycle (Spec R) ℚ}
    (hD : IsRatCartier D) : IsRatLinearlyEquivalent D 0 :=
  hD.isRatLinearlyEquivalent_zero

/-- **Remark 10.6**, by
`AlgebraicGeometry.IsRatCartier.isRatLinearlyEquivalent_ratCartierPullback_zero`. -/
theorem rem_klt_models_divisors_pullbacks_from_base {R : CommRingCat.{u}}
    [IsLocalRing R] [IsNormal (Spec R)] [IsLocallyNoetherian (Spec R)] [IsNormal Y]
    [IsLocallyNoetherian Y] (h : Y ⟶ Spec R)
    (hh : IsMaximallyDominating h)
    {D : AlgebraicCycle (Spec R) ℚ} (hD : IsRatCartier D) :
    IsRatLinearlyEquivalent (AlgebraicGeometry.ratCartierPullback h hh hD) 0 :=
  hD.isRatLinearlyEquivalent_ratCartierPullback_zero h hh

end Divisors

section Ample

variable {V X : Scheme.{u}}

/-- **Remark 10.6**, by
`AlgebraicGeometry.isRelativelyAmple_iff_isAmple_of_isAffine`. -/
theorem rem_klt_models_divisors_relative_ampleness [IsAffine X] (h : V ⟶ X) (L : V.Modules)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 L] :
    Stacks.RelativeAmple.IsRelativelyAmple h L ↔ Scheme.Modules.IsAmple V L :=
  isRelativelyAmple_iff_isAmple_of_isAffine h L

/-- **Remark 10.6**, by
`AlgebraicGeometry.isRatAmple_iff_isAmple_divisorSheaf`. -/
theorem rem_klt_models_divisors_independence [IsNormal V] [IsLocallyNoetherian V]
    {D : AlgebraicCycle V ℚ} {E : AlgebraicCycle V ℤ}
    {r : ℕ} (hr : 0 < r) (hE : E.toRat = r • D) (hl : E.IsLocallyPrincipal)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 (divisorSheaf E)] :
    IsRatAmple D ↔ Scheme.Modules.IsAmple V (divisorSheaf E) :=
  isRatAmple_iff_isAmple_divisorSheaf hr hE hl

/-- **Remark 10.6**, by
`AlgebraicGeometry.invertibleCurveDegree_pullback_eq_intersectionNumber`. -/
theorem rem_klt_models_divisors_intersection_numbers (h : V ⟶ X) [IsProper h] {w : X}
    {C : Scheme.{u}} (i : C ⟶ h.fiber w) [IsClosedImmersion i] (hC : topologicalKrullDim C ≤ 1)
    (L : V.Modules)
    [SheafOfModules.IsInvertible V.presheaf V.ringCatSheaf.2 L] :
    invertibleCurveDegree (X.residueField w) (i ≫ h.fiberToSpecResidueField w) hC
        ((Scheme.Modules.pullback (i ≫ h.fiberι w)).obj L) =
      intersectionNumber (X.residueField w) (h.fiberToSpecResidueField w) i 1 hC
        (fun _ ↦ (Scheme.Modules.pullback (h.fiberι w)).obj L) :=
  invertibleCurveDegree_pullback_eq_intersectionNumber h i hC L

end Ample

/-! ### Remark 10.6 and Lemma 10.14: nef divisors -/

section Nef

variable {V X : Scheme.{u}} [IsNormal V] [IsLocallyNoetherian V]

/-- **Remark 10.6**, by
`AlgebraicGeometry.IsRelativelyNef.add`. -/
theorem rem_klt_models_divisors_nef_sums {h : V ⟶ X} [IsProper h] {D D' : AlgebraicCycle V ℚ}
    (hD : IsRelativelyNef h D) (hD' : IsRelativelyNef h D') :
    IsRelativelyNef h (D + D') :=
  hD.add hD'

/-- **Remark 10.6**, by
`AlgebraicGeometry.IsRatAmple.isRelativelyNef`. -/
theorem rem_klt_models_divisors_ample_nef {D : AlgebraicCycle V ℚ} (hD : IsRatAmple D)
    (h : V ⟶ X) [IsProper h] :
    IsRelativelyNef h D :=
  hD.isRelativelyNef h

/-- **Lemma 10.14**, by
`AlgebraicGeometry.closedSupport_eq_preimage_of_isRelativelyNef_neg`. -/
theorem lem_klt_models_fiber {W X : Scheme.{u}} [IsNormal X]
    [IsIntegral X] [IsNoetherian X] [IsNormal W] [IsLocallyNoetherian W] (π : W ⟶ X) [IsProper π]
    (hπ : IsBirational π) {x : X} {E : AlgebraicCycle W ℚ} (hE : 0 ≤ E)
    (hE0 : E ≠ 0) (hC : IsRatCartier E) (hsupp : (E.closedSupport : Set W) ⊆ π ⁻¹' {x})
    (hnef : IsRelativelyNef π (-E)) : (E.closedSupport : Set W) = π ⁻¹' {x} :=
  closedSupport_eq_preimage_of_isRelativelyNef_neg π hπ hE hE0 hC hsupp hnef

end Nef

/-! ### Remark 10.8, Lemma 10.9 (1) and Lemma 10.11: models -/

section Models

open NormalModel

variable {X : Scheme.{u}}

/-- **Remark 10.8**, by
`AlgebraicGeometry.NormalModel.not_isExceptionalOverBase_iff`. -/
theorem rem_klt_models_center [IsNoetherian X] [IsNormal X] (V : NormalModel X)
    {y : V.scheme} (hy : coheight y = 1) : ¬ V.IsExceptionalOverBase y ↔
      ∃ (w : X) (hw : coheight w = 1), y = strictTransform V.ρ V.isBirational hw :=
  NormalModel.not_isExceptionalOverBase_iff V hy

/-- **Remark 10.8**, by
`AlgebraicGeometry.NormalModel.IsBirationalTransform.center_eq`. -/
theorem rem_klt_models_center_transform [IsIntegral X] [X.IsSeparated] {V V' : NormalModel X}
    {y : V.scheme} {y' : V'.scheme} (h : IsBirationalTransform y y') :
    V'.center y' = V.center y :=
  h.center_eq

/-- **Lemma 10.9 (1)**, by
`AlgebraicGeometry.NormalModel.localSubring_injective`. -/
theorem lem_klt_models_transforms_unique [IsIntegral X] [X.IsSeparated] (V : NormalModel X) :
    Function.Injective V.localSubring :=
  V.localSubring_injective

/-- **Lemma 10.9 (1)**, by
`AlgebraicGeometry.NormalModel.exists_isBirationalTransform_iff`. -/
theorem lem_klt_models_transforms_unique_strict_transforms [IsIntegral X] [IsNoetherian X]
    [X.IsSeparated] {V V' : NormalModel X} (ψ : V' ⟶ V) {y' : V'.scheme} :
    (∃ y : V.scheme, IsBirationalTransform y y') ↔ ∃ (y : V.scheme) (hy : coheight y = 1),
      y' = strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy :=
  NormalModel.exists_isBirationalTransform_iff ψ

/-- **Lemma 10.9 (1)**, by
`AlgebraicGeometry.NormalModel.isBirationalTransform_strictTransform`. -/
theorem lem_klt_models_transforms_unique_transform [IsIntegral X] [IsNoetherian X]
    {V V' : NormalModel X} (ψ : V' ⟶ V) {y : V.scheme} (hy : coheight y = 1) :
    IsBirationalTransform y (strictTransform (Hom.scheme ψ) (isBirational_scheme ψ) hy) :=
  NormalModel.isBirationalTransform_strictTransform ψ hy

/-- **Lemma 10.11 (1)**, by
`AlgebraicGeometry.NormalModel.birationalTransform_principalCycle`. -/
theorem lem_klt_models_push_push_functions [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
    {V' V : NormalModel X} (ψ : V' ⟶ V) (f : X.GenericFunctions) :
    V'.birationalTransform V
        (principalCycle (V'.ρ.genericPullback V'.isBirational.isMaximallyDominating f)) =
      principalCycle (V.ρ.genericPullback V.isBirational.isMaximallyDominating f) :=
  NormalModel.birationalTransform_principalCycle ψ f

/-- **Lemma 10.11 (2)**, by
`AlgebraicGeometry.NormalModel.eq_zero_of_isRatLinearlyEquivalent_zero`. -/
theorem lem_klt_models_push_zero [IsIntegral X] [IsNoetherian X] [X.IsSeparated]
    {V' V : NormalModel X} (ψ : V' ⟶ V) {Ξ : AlgebraicCycle V'.scheme ℚ}
    (h : IsRatLinearlyEquivalent Ξ 0) (h0 : V'.birationalTransform V Ξ = 0) : Ξ = 0 :=
  NormalModel.eq_zero_of_isRatLinearlyEquivalent_zero ψ h h0

end Models

/-! ### Lemma 10.12: birational morphisms and function fields -/

section FunctionFields

/-- **Lemma 10.12**, by
`FourierMukai.AlgebraicSpace.isBirationalHom_schemeSpaceMap_of_bijective_functionFieldMap`. -/
theorem lem_klt_models_birational {B : BigFppfSite.{u}} {S : Scheme.{u}}
    {hS : B.Contains S} {V T : BigFppfOver B S hS} (ψ : V ⟶ T)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map ψ)]
    [IsDominant ((BigFppfOver.toScheme B S hS).map ψ)]
    (h : Function.Bijective (functionFieldMap ((BigFppfOver.toScheme B S hS).map ψ))) :
    FourierMukai.AlgebraicSpace.IsBirationalHom (schemeSpaceMap ψ) :=
  FourierMukai.AlgebraicSpace.isBirationalHom_schemeSpaceMap_of_bijective_functionFieldMap ψ h

end FunctionFields

/-! ### Lemma 10.13: supports of effective divisors -/

section Support

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]
  {E : AlgebraicCycle W ℚ} {n : ℕ} {Ω : W.Opens} {g : W.GenericFunctions}

/-- **Lemma 10.13**, by
`AlgebraicGeometry.IsLocalEquation.exists_section`. -/
theorem lem_klt_models_support (hg : IsLocalEquation E n Ω g) (hE : 0 ≤ E) :
    ∃ s : Γ(W, Ω), ∀ (η : genericPoints W) (hη : η.1 ∈ Ω),
      W.presheaf.germ Ω η.1 hη s = g η :=
  hg.exists_section hE

/-- **Lemma 10.13**, by
`AlgebraicGeometry.IsLocalEquation.isUnit_germ_iff`. -/
theorem lem_klt_models_support_units (hg : IsLocalEquation E n Ω g) (hn : 0 < n) {s : Γ(W, Ω)}
    (hs : ∀ (η : genericPoints W) (hη : η.1 ∈ Ω), W.presheaf.germ Ω η.1 hη s = g η) {w : W}
    (hw : w ∈ Ω) : IsUnit (W.presheaf.germ Ω w hw s) ↔ w ∉ E.closedSupport :=
  hg.isUnit_germ_iff hn hs hw

/-- **Lemma 10.13**, by
`AlgebraicGeometry.closedSupport_ratCartierPullback`. -/
theorem lem_klt_models_support_pullbacks [IsNormal Y] [IsLocallyNoetherian Y] (h : Y ⟶ W)
    (hh : IsMaximallyDominating h) (hC : IsRatCartier E) (hE : 0 ≤ E) :
    ((ratCartierPullback h hh hC).closedSupport : Set Y) = h ⁻¹' E.closedSupport :=
  closedSupport_ratCartierPullback h hh hC hE

end Support

/-! ### Remark 10.15: the ideal of a rounded divisor -/

section RoundedIdeal

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W]

/-- **Remark 10.15**, by
`AlgebraicGeometry.isEffectiveCartierDivisor_divisorIdeal_neg_roundUp`. -/
theorem rem_klt_models_round [IsNormal Y] [IsLocallyNoetherian Y] (hY : IsRegular Y)
    {G : AlgebraicCycle Y ℚ} (hG : G.IsWeilDivisor) (h0 : 0 ≤ G) :
    Stacks.Divisors.IsEffectiveCartierDivisor (divisorIdeal (-G.roundUp)) :=
  isEffectiveCartierDivisor_divisorIdeal_neg_roundUp hY hG h0

/-- **Remark 10.15**, by
`AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.isLocallyPrincipal_of_isRegular`. -/
theorem rem_klt_models_round_cartier [IsNormal Y] [IsLocallyNoetherian Y] (hY : IsRegular Y)
    {D : AlgebraicCycle Y ℤ} (hD : D.IsWeilDivisor) : D.IsLocallyPrincipal :=
  hD.isLocallyPrincipal_of_isRegular hY

/-- **Remark 10.15**, by
`AlgebraicGeometry.mem_ideal_divisorIdeal_iff_isDivisorSection`. -/
theorem rem_klt_models_round_sections {D : AlgebraicCycle W ℤ} (h0 : D ≤ 0)
    (U : W.affineOpens) {t : Γ(W, U)} {f : W.GenericFunctions}
    (hf : ∀ (η : genericPoints W) (hη : η.1 ∈ U.1), W.presheaf.germ U.1 η.1 hη t = f η) :
    t ∈ (divisorIdeal D).ideal U ↔ IsDivisorSection D U f :=
  mem_ideal_divisorIdeal_iff_isDivisorSection h0 U hf

end RoundedIdeal

end

end Lan26m
