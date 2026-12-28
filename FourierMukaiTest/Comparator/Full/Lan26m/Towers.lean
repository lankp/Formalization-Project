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
import FourierMukai.AlgebraicSpace.Coherent.InfinitesimalNeighbourhoodMorphisms
import FourierMukai.DirectImageLocalization.AcyclicChain.Equivalence
import FourierMukai.DirectImageLocalization.BaseIdeal.Cofinal

/-!
# The solution of the third-tier comparator for [Lan26m]: chains of ideals

The statements of `Preprints/Full/Lan26m.lean` on the infinitesimal neighbourhoods of a closed
subspace and on chains of ideals (Section 7), proved from the library's tagged theorems.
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

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open AlgebraicGeometry.BigFppfOver

attribute [local instance] ObjectProperty.preservesFiniteLimits_ι_of_isWeakSerreClass
  ObjectProperty.preservesFiniteColimits_ι_of_isWeakSerreClass

variable {V : AlgebraicSpaces B S hS}

/-- **Lemma 7.1 (1)**, by
`FourierMukai.AlgebraicSpace.isEquivalence_cohSupportedDerivedBoundedToDbCohSupported`. -/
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
`FourierMukai.AlgebraicSpace.exists_arrow_iso_push_nthOrderNeighbourhood`. -/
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
`FourierMukai.AlgebraicSpace.exists_push_nthOrderNeighbourhoodMap_eq_zero`. -/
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
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_cofinal`. -/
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
`FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_isAcyclicChain`. -/
theorem thm_tower (f : Y ⟶ Affine.space U) (hU : IsNoetherianSpace (Affine.space U))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) {x : Pts (Affine.space U)} (hx : IsClosedPt x)
    {I : ℕ → (SheafOfModules.unit (structureRingSheaf B S hS Y)).Submodule}
    (hI : IsAcyclicChain f I) : (quotientPush f hU hf hx).IsEquivalence :=
  isEquivalence_quotientPush_of_isAcyclicChain f hU hf h hx hI

end

end Lan26m
