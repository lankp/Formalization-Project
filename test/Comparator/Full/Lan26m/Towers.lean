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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.InfinitesimalNeighbourhoodMorphisms
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicChain.Equivalence
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Cofinal

/-!
# The solution of the third-tier comparator for [Lan26m]: chains of ideals

The statements of `Preprints/Full/Lan26m.lean` on the infinitesimal neighbourhoods of a closed
subspace and on chains of ideals (Section 7), proved from the library's tagged theorems.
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

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open AlgebraicGeometry.BigFppfOver

attribute [local instance] ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass

variable {V : AlgebraicSpaces B S hS}

/-- **Lemma 7.1 (1)**, by
`DCAG.AlgebraicSpace.isEquivalence_cohSupportedDerivedBoundedToDbCohSupported`. -/
theorem lem_towers_representatives_equivalence (hV : IsNoetherianSpace V)
    (Z : ClosedSubspaces B S hS V.1) :
    ∃ Φ : DerivedCategory.Bounded
          (cohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))).FullSubcategory ⥤
        (DbCohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))).FullSubcategory,
      Nonempty (Φ ⋙ ObjectProperty.ι _ ≅ DerivedCategory.Bounded.ι ⋙
        (cohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι))).ι.mapDerivedCategory ⋙
          (isCoherent.{u, u} B S hS V.1 V.2).ι.mapDerivedCategory) ∧ Φ.IsEquivalence :=
  ⟨cohSupportedDerivedBoundedToDbCohSupported hV _, ⟨Iso.refl _⟩,
    isEquivalence_cohSupportedDerivedBoundedToDbCohSupported hV Z⟩

/-- **Lemma 7.1 (2)**, by
`DCAG.AlgebraicSpace.exists_arrow_iso_push_nthOrderNeighbourhood`. -/
theorem lem_towers_representatives_morphisms (hV : IsNoetherianSpace V)
    (Z : ClosedSubspaces B S hS V.1) {E E' : D B S hS V}
    (hE : DbCohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) E)
    (hE' : DbCohSupported V (Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)) E') (φ : E ⟶ E') :
    ∃ (n : ℕ) (C C' : D B S hS (closedSubspaceSpace B S hS V (nthOrderNeighbourhood B S hS V Z n)))
      (φn : C ⟶ C'), DbCoh _ C ∧ DbCoh _ C' ∧
        Nonempty (Arrow.mk ((push (nthOrderNeighbourhoodInclusion B S hS V Z n)).map φn) ≅
          Arrow.mk φ) :=
  exists_arrow_iso_push_nthOrderNeighbourhood hV Z hE hE' φ

/-- **Lemma 7.1 (3)**, by
`DCAG.AlgebraicSpace.exists_push_nthOrderNeighbourhoodMap_eq_zero`. -/
theorem lem_towers_representatives_zero (hV : IsNoetherianSpace V)
    (Z : ClosedSubspaces B S hS V.1) (n : ℕ)
    {C C' : D B S hS (closedSubspaceSpace B S hS V (nthOrderNeighbourhood B S hS V Z n))}
    (hC : DbCoh _ C) (hC' : DbCoh _ C') (φ : C ⟶ C')
    (hφ : (push (nthOrderNeighbourhoodInclusion B S hS V Z n)).map φ = 0) :
    ∃ (m : ℕ) (_ : n ≤ m)
      (i : closedSubspaceSpace B S hS V (nthOrderNeighbourhood B S hS V Z n) ⟶
        closedSubspaceSpace B S hS V (nthOrderNeighbourhood B S hS V Z m)),
      i ≫ nthOrderNeighbourhoodInclusion B S hS V Z m =
        nthOrderNeighbourhoodInclusion B S hS V Z n ∧ (push i).map φ = 0 :=
  have ⟨m, h, h0⟩ := exists_push_nthOrderNeighbourhoodMap_eq_zero hV Z n hC hC' φ hφ
  ⟨m, h, nthOrderNeighbourhoodMap Z h, nthOrderNeighbourhoodMap_comp_inclusion Z h, h0⟩

variable {Y : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]

/-- **Proposition 7.2**, by
`DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_cofinal`. -/
theorem prop_cofinal (f : Y ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    (hΛ : ∀ b : ℕ, 1 ≤ b → ∃ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ Y)
      (J : Ideal Γ((toScheme B S hS).obj U, ⊤))
      (p : Z ⟶ Affine.space (specQuotientOverSite B S hS U J))
      (hJ : IsNoetherianSpace (Affine.space (specQuotientOverSite B S hS U J)))
      (hp : IsProperHom p) (x' : Pts (Affine.space (specQuotientOverSite B S hS U J)))
      (hx' : IsClosedPt x'),
      IsClosedImmersion B S hS i.hom ∧ p ≫ specQuotientHom J = i ≫ f ∧
        kernelIdealSheaf B S hS i ≤
          baseIdealSheaf f (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ b) ∧
        J ≤ IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤) ^ b ∧
        (quotientPush p hJ hp hx').Faithful) :
    (quotientPush f hU hf hx).Full ∧ (quotientPush f hU hf hx).Faithful :=
  full_and_faithful_quotientPush_of_cofinal f hU hf h hx hΛ

/-- **Theorem 7.4**, by
`DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_isAcyclicChain`. -/
theorem thm_tower (f : Y ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    {I : ℕ → (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule}
    (hI : IsAcyclicChain f I) : (quotientPush f hU hf hx).IsEquivalence :=
  isEquivalence_quotientPush_of_isAcyclicChain f hU hf h hx hI

end

end Lan26m
