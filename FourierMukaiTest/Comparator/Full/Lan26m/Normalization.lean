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
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Birational
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Dominant
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Dualizing
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.GenericFibre

/-!
# The solution of the third-tier comparator for [Lan26m]: normalization in finite algebras

The statements of `Preprints/Full/Lan26m.lean` on the normalization of a scheme in a finite algebra
over its function field (Lemmas 9.16 (1), (2) and 9.17), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Section 9: normalization in a finite algebra over the function field -/

section Normalization

open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

section

variable {W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W] [AlgebraicGeometry.IsIntegral W]
  {L : CommRingCat.{u}} (φ : W.functionField ⟶ L)

omit [AlgebraicGeometry.IsNoetherian W] in
/-- **Lemma 9.16 (1)**, by
`AlgebraicGeometry.Scheme.isFinite_and_surjective_fromNormalizationIn`. -/
theorem lem_vanishing_hurwitz_finite [_root_.IsReduced L] (hφ : φ.hom.Finite) [Nontrivial L]
    (hW : IsQuasiExcellentScheme W) :
    IsFinite (fromNormalizationIn φ) ∧ Surjective (fromNormalizationIn φ) :=
  isFinite_and_surjective_fromNormalizationIn φ hφ hW

/-- **Lemma 9.16 (1)**, by
`AlgebraicGeometry.Scheme.isNormal_and_isExcellentScheme_and_isNoetherian_normalizationIn`. -/
theorem lem_vanishing_hurwitz_finite_source [_root_.IsReduced L] (hφ : φ.hom.Finite)
    (hW : IsExcellentScheme W) :
    IsNormal (normalizationIn φ) ∧ IsExcellentScheme (normalizationIn φ) ∧
      AlgebraicGeometry.IsNoetherian (normalizationIn φ) :=
  isNormal_and_isExcellentScheme_and_isNoetherian_normalizationIn φ hφ hW

/-- **Lemma 9.16 (1)**, by
`AlgebraicGeometry.Scheme.exists_isDualizingComplex_properShriek_fromNormalizationIn`. -/
theorem lem_vanishing_hurwitz_finite_dualizing_complex [_root_.IsReduced L] (hφ : φ.hom.Finite)
    (hW : IsQuasiExcellentScheme W) :
    ∃ _ : AlgebraicGeometry.IsNoetherian (normalizationIn φ),
      ∀ ω : quasiCoherentDerivedCategory W, IsDualizingComplex ω.obj →
        IsDualizingComplex ((properShriek (fromNormalizationIn φ)).obj ω).obj :=
  exists_isDualizingComplex_properShriek_fromNormalizationIn hW φ hφ

/-- **Lemma 9.16 (1)**, by
`AlgebraicGeometry.Scheme.exists_iso_normalizationIn_connectedComponent`. -/
theorem lem_vanishing_hurwitz_finite_components [_root_.IsReduced L] (hφ : φ.hom.Finite)
    (hW : IsQuasiExcellentScheme W) :
    Function.Bijective (fun p : Spec L ↦ (ConnectedComponents.mk (toNormalizationIn φ p) :
      _root_.ConnectedComponents (normalizationIn φ))) ∧
      ∀ p : Spec L, ∃ U : (normalizationIn φ).Opens,
        (U : Set (normalizationIn φ)) = _root_.connectedComponent (toNormalizationIn φ p) ∧
          AlgebraicGeometry.IsIntegral U ∧ fromNormalizationIn φ '' U = Set.univ ∧
            ∃ e : U.toScheme ≅ normalizationIn (φ ≫ StructureSheaf.toStalk L p),
              e.hom ≫ fromNormalizationIn _ = U.ι ≫ fromNormalizationIn φ :=
  exists_iso_normalizationIn_connectedComponent hW φ hφ

omit [AlgebraicGeometry.IsNoetherian W] in
/-- **Lemma 9.16 (1)**, by `AlgebraicGeometry.Scheme.isIso_stalkMap_toNormalizationIn`. -/
theorem lem_vanishing_hurwitz_finite_function_fields (hφ : φ.hom.Finite) (p : Spec L) :
    IsIso ((toNormalizationIn φ).stalkMap p) :=
  isIso_stalkMap_toNormalizationIn φ hφ p

/-- **Lemma 9.16 (1)**, by
`AlgebraicGeometry.Scheme.exists_iso_normalizationIn_dominantFunctionFieldMap`. -/
theorem lem_vanishing_hurwitz_finite_covers {V : Scheme.{u}} [AlgebraicGeometry.IsIntegral V]
    [IsNormal V] (g : V ⟶ W) [IsFinite g] [IsDominant g] :
    ∃ e : V ≅ normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap g)),
      e.hom ≫ fromNormalizationIn _ = g :=
  exists_iso_normalizationIn_dominantFunctionFieldMap g

end

section

variable {W V : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] [IsNormal V]
  [IsLocallyNoetherian V] (g : V ⟶ W) (hg : IsMaximallyDominating g)

include hg in
/-- **Lemma 9.16 (2)**, by `AlgebraicGeometry.coheight_apply_of_isFinite`. -/
theorem lem_vanishing_hurwitz_divisors [IsFinite g] (x : V) : coheight (g x) = coheight x :=
  coheight_apply_of_isFinite g hg x

include hg in
/-- **Lemma 9.16 (2)**, by `AlgebraicGeometry.finite_setOf_coheight_eq_one_and_exists`. -/
theorem lem_vanishing_hurwitz_divisors_over [IsFinite g] {w : W} (hw : coheight w = 1) :
    {x : V | coheight x = 1 ∧ g x = w}.Finite ∧
      ∀ η ∈ genericPoints V, g η ⤳ w → ∃ x, coheight x = 1 ∧ η ⤳ x ∧ g x = w :=
  finite_setOf_coheight_eq_one_and_exists g hg hw

include hg in
/-- **Lemma 9.16 (2)**, by `AlgebraicGeometry.one_le_ramificationIndex`. -/
theorem lem_vanishing_hurwitz_divisors_positive {x : V} (hx : coheight x = 1)
    (hgx : coheight (g x) = 1) : 1 ≤ g.ramificationIndex x :=
  one_le_ramificationIndex g hg hx hgx

/-- **Lemma 9.16 (2)**, by `AlgebraicGeometry.orderAt_genericPullback_eq_ramificationIndex_mul`. -/
theorem lem_vanishing_hurwitz_divisors_orders {x : V} (hx : coheight x = 1)
    (hgx : coheight (g x) = 1) (f : W.GenericFunctions) :
    V.orderAt (g.genericPullback hg f) x = g.ramificationIndex x * W.orderAt f (g x) :=
  orderAt_genericPullback_eq_ramificationIndex_mul g hg hx hgx f

omit [IsNormal W] [IsLocallyNoetherian W] [IsNormal V] [IsLocallyNoetherian V] in
/-- **Lemma 9.16 (2)**, by `AlgebraicGeometry.finitePullback_apply`. -/
theorem lem_vanishing_hurwitz_divisors_coefficients [IsFinite g] (D : AlgebraicCycle W ℚ) (x : V) :
    finitePullback g D x = g.ramificationIndex x * D (g x) :=
  finitePullback_apply g D x

/-- **Lemma 9.16 (2)**, by `AlgebraicGeometry.ratCartierPullback_eq_and_isRatCartier`. -/
theorem lem_vanishing_hurwitz_divisors_pullback [IsFinite g] {D : AlgebraicCycle W ℚ}
    (hD : IsRatCartier D) :
    ratCartierPullback g hg hD = finitePullback g D ∧ IsRatCartier (finitePullback g D) :=
  ratCartierPullback_eq_and_isRatCartier g hg hD

end

section

variable {W Y : Scheme.{u}}

/-- **Lemma 9.17**, by
`AlgebraicGeometry.Scheme.exists_isIntegral_and_bijective_dominantFunctionFieldMap`. -/
theorem lem_vanishing_finite_models [AlgebraicGeometry.IsIntegral W] (hW : IsExcellentScheme W)
    [IsNormal Y] (h : Y ⟶ W) [LocallyOfFiniteType h] (hh : IsBirational h) :
    ∃ (_ : AlgebraicGeometry.IsIntegral Y) (_ : IsDominant h),
      Function.Bijective (dominantFunctionFieldMap h) ∧ IsExcellentScheme Y :=
  exists_isIntegral_and_bijective_dominantFunctionFieldMap hW h hh

/-- **Lemma 9.17**, by
`AlgebraicGeometry.Scheme.exists_isDualizingComplex_properShriek_of_isProper`. -/
theorem lem_vanishing_finite_models_dualizing_complex [AlgebraicGeometry.IsNoetherian W] (h : Y ⟶ W)
    [IsProper h] :
    ∃ _ : AlgebraicGeometry.IsNoetherian Y, ∀ ω : quasiCoherentDerivedCategory W,
      IsDualizingComplex ω.obj → IsDualizingComplex ((properShriek h).obj ω).obj :=
  exists_isDualizingComplex_properShriek_of_isProper h

variable [AlgebraicGeometry.IsIntegral W] [AlgebraicGeometry.IsIntegral Y] {L : CommRingCat.{u}}

/-- **Lemma 9.17**, by `AlgebraicGeometry.Scheme.existsUnique_normalizationIn_hom`. -/
theorem lem_vanishing_finite_models_morphism (h : Y ⟶ W) [IsDominant h]
    (ψ : Y.functionField ⟶ L) :
    ∃! hL : normalizationIn ψ ⟶
        normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ),
      hL ≫ fromNormalizationIn _ = fromNormalizationIn ψ ≫ h ∧
        toNormalizationIn ψ ≫ hL = toNormalizationIn _ :=
  existsUnique_normalizationIn_hom h ψ

/-- **Lemma 9.17**, by
`AlgebraicGeometry.Scheme.isProper_and_isBirational_of_comp_fromNormalizationIn`. -/
theorem lem_vanishing_finite_models_morphism_properties [AlgebraicGeometry.IsNoetherian W]
    [IsNormal W] (hW : IsQuasiExcellentScheme W) (h : Y ⟶ W) [IsProper h] [IsDominant h]
    (hh : IsBirational h) [_root_.IsReduced L] (ψ : Y.functionField ⟶ L) (hψ : ψ.hom.Finite)
    {hL : normalizationIn ψ ⟶ normalizationIn (CommRingCat.ofHom (dominantFunctionFieldMap h) ≫ ψ)}
    (h₁ : hL ≫ fromNormalizationIn _ = fromNormalizationIn ψ ≫ h)
    (h₂ : toNormalizationIn ψ ≫ hL = toNormalizationIn _) :
    IsProper hL ∧ IsBirational hL ∧ fromNormalizationIn _ ⁻¹ᵁ h.isoOpen ≤ hL.isoOpen :=
  isProper_and_isBirational_of_comp_fromNormalizationIn hW h hh ψ hψ h₁ h₂

end

end Normalization

end

end Lan26m
