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
import SchemeTheory.Divisors.Ramification.Basic
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Birational
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Dominant
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Dualizing
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.GenericFibre

/-!
# The solution of the third-tier comparator for [Lan26m]: normalization in finite algebras

The statements of `preprints/Full/Lan26m.lean` on the normalization of a scheme in a finite algebra
over its function field (Lemmas 9.16 (1), (2) and 9.17), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Section 9: normalization in a finite algebra over the function field -/

section Normalization

open DCAG.Duality AlgebraicGeometry.Scheme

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
