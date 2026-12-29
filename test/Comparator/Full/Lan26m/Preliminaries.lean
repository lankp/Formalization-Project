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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedEquivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedGlobalSections
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedRestrictScalars
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.PowerTorsion
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EtaleLocality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.FlatPullback
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularBaseChange
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Equivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Modules
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Morphisms
import TriangulatedCategories.Mates.Components
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Projection
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Splitting
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Limits.Hom
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Limits.Module
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Limits.Object
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.HomBaseChange
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.Localization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ZariskiSite
import Preliminaries.CommutativeAlgebra.AdicCompletion.ResidueField

/-!
# The solution of the third-tier comparator for [Lan26m]: preliminaries

The statements of `Preprints/Full/Lan26m.lean` on Verdier quotients, base change, the
Zariski site and local rings (Section 2), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
open DCAG.DirectImageLocalization
open DCAG.IntegralTransform DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

section

attribute [-instance] modules_abelian

section Mates

universe v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄

variable {C : Type u₁} {D : Type u₂} {C' : Type u₃} {D' : Type u₄}
  [Category.{v₁} C] [Category.{v₂} D] [Category.{v₃} C'] [Category.{v₄} D']
  {F : C ⥤ D} {G : D ⥤ C} {F' : C' ⥤ D'} {G' : D' ⥤ C'} {H : C ⥤ C'} {K : D ⥤ D'}

/-- **Lemma 2.3 (1)**, by `DCAG.CategoricalPreliminaries.existsUnique_app_eq_homEquiv`. -/
theorem lem_preliminaries_mates_natural (adj : F ⊣ G) (adj' : F' ⊣ G') (α : H ⋙ F' ⟶ F ⋙ K) :
    ∃! β : G ⋙ H ⟶ K ⋙ G', ∀ B : D,
      β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)) :=
  DCAG.CategoricalPreliminaries.existsUnique_app_eq_homEquiv adj adj' α

/-- **Lemma 2.3 (2)**, by `DCAG.CategoricalPreliminaries.map_mate_app_comp_counit`. -/
theorem lem_preliminaries_mates_counit (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) {β : G ⋙ H ⟶ K ⋙ G'}
    (hβ : ∀ B, β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)))
    (B : D) :
    F'.map (β.app B) ≫ adj'.counit.app (K.obj B) =
      α.app (G.obj B) ≫ K.map (adj.counit.app B) := by
  obtain rfl := (existsUnique_app_eq_homEquiv adj adj' α).unique hβ
    (mate_app_eq_homEquiv adj adj' α)
  exact map_mate_app_comp_counit adj adj' α B

/-- **Lemma 2.3 (3)**, by `DCAG.CategoricalPreliminaries.map_unit_comp_mate_app`. -/
theorem lem_preliminaries_mates_unit (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) {β : G ⋙ H ⟶ K ⋙ G'}
    (hβ : ∀ B, β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)))
    (A : C) :
    H.map (adj.unit.app A) ≫ β.app (F.obj A) =
      adj'.unit.app (H.obj A) ≫ G'.map (α.app A) := by
  obtain rfl := (existsUnique_app_eq_homEquiv adj adj' α).unique hβ
    (mate_app_eq_homEquiv adj adj' α)
  exact map_unit_comp_mate_app adj adj' α A

/-- **Lemma 2.3 (4)**, by `DCAG.CategoricalPreliminaries.isIso_mate_of_isEquivalence`. -/
theorem lem_preliminaries_mates_equivalence (adj : F ⊣ G) (adj' : F' ⊣ G')
    (α : H ⋙ F' ⟶ F ⋙ K) {β : G ⋙ H ⟶ K ⋙ G'}
    (hβ : ∀ B, β.app B = adj'.homEquiv _ _ (α.app (G.obj B) ≫ K.map (adj.counit.app B)))
    [H.IsEquivalence] [K.IsEquivalence] [IsIso α] : IsIso β := by
  obtain rfl := (existsUnique_app_eq_homEquiv adj adj' α).unique hβ
    (mate_app_eq_homEquiv adj adj' α)
  exact isIso_mate_of_isEquivalence adj adj' α

end Mates

section EtaleLocality

universe v

variable {ι : Type v} {U : ι → AlgebraicSpaces B S hS} {φ : ∀ i, U i ⟶ X}

/-- **Lemma 2.4 (1)**, by `DCAG.AlgebraicSpace.isZero_of_forall_isZero_pull`. -/
theorem lem_sites_local_zero_objects (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) (E : D B S hS X)
    (h : ∀ i, IsZero ((pull (φ i)).obj E)) : IsZero E :=
  DCAG.AlgebraicSpace.isZero_of_forall_isZero_pull hφ hcov E h

/-- **Lemma 2.4 (1)**, by `DCAG.AlgebraicSpace.isIso_of_forall_isIso_pull_map`. -/
theorem lem_sites_local_zero_morphisms (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {E F : D B S hS X} (f : E ⟶ F)
    (h : ∀ i, IsIso ((pull (φ i)).map f)) : IsIso f :=
  DCAG.AlgebraicSpace.isIso_of_forall_isIso_pull_map hφ hcov f h

/-- **Lemma 2.4 (1)**, by
`DCAG.AlgebraicSpace.dqc_iff_and_isLE_iff_and_isGE_iff_forall_pull`. -/
theorem lem_sites_local_zero (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) (E : D B S hS X) (n : ℤ) :
    (Dqc X E ↔ ∀ i, Dqc (U i) ((pull (φ i)).obj E)) ∧
      (E.IsLE n ↔ ∀ i, ((pull (φ i)).obj E).IsLE n) ∧
      (E.IsGE n ↔ ∀ i, ((pull (φ i)).obj E).IsGE n) :=
  DCAG.AlgebraicSpace.dqc_iff_and_isLE_iff_and_isGE_iff_forall_pull hφ hcov E n

/-- **Lemma 2.4 (2)**, by `DCAG.AlgebraicSpace.forall_coh_homology_iff_forall_pull`. -/
theorem lem_sites_local_coherent
    (hX : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {E : D B S hS X} (hE : Dqc X E) :
    (∀ n, coh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n).obj E)) ↔
      ∀ i n, coh (U i) ((DerivedCategory.homologyFunctor
        (Space.Modules.{u, u} B S hS (U i).1 (U i).2) n).obj ((pull (φ i)).obj E)) :=
  DCAG.AlgebraicSpace.forall_coh_homology_iff_forall_pull hX hφ hcov hE

/-- **Lemma 2.4 (3)**, by `DCAG.AlgebraicSpace.supp_subset_iff_forall_supp_pull_subset`. -/
theorem lem_sites_local_support (hφ : ∀ i, IsEtale B S hS (φ i).hom)
    (hcov : ∀ x : Pts X, ∃ i, x ∈ Set.range (ptsMap (φ i))) {T : Set (Pts X)} (hT : IsClosed T)
    (E : D B S hS X) :
    supp X E ⊆ T ↔ ∀ i, supp (U i) ((pull (φ i)).obj E) ⊆ ptsMap (φ i) ⁻¹' T :=
  DCAG.AlgebraicSpace.supp_subset_iff_forall_supp_pull_subset hφ hcov hT E

end EtaleLocality

section EtaleFunctors

variable {Y' U : AlgebraicSpaces B S hS} {f : Y ⟶ X} {φ : U ⟶ X} {q : Y' ⟶ Y} {p : Y' ⟶ U}

/-- **Lemma 2.4 (4)**, by `DCAG.AlgebraicSpace.nonempty_push_comp_pull_iso_of_isEtale`. -/
theorem lem_sites_local_functors (sq : IsPullback q p f φ)
    (hφ : IsEtale B S hS φ.hom) : Nonempty (push f ⋙ pull φ ≅ pull q ⋙ push p) :=
  DCAG.AlgebraicSpace.nonempty_push_comp_pull_iso_of_isEtale sq hφ

/-- **Lemma 2.4 (4)**, by `DCAG.AlgebraicSpace.nonempty_pull_comp_pull_iso`. -/
theorem lem_sites_local_functors_derived_pullback (sq : CommSq q p f φ) :
    Nonempty (pull f ⋙ pull q ≅ pull φ ⋙ pull p) :=
  DCAG.AlgebraicSpace.nonempty_pull_comp_pull_iso sq

/-- **Lemma 2.4 (4)**, by `DCAG.AlgebraicSpace.nonempty_uncurry_tensor_comp_pull_iso`. -/
theorem lem_sites_local_functors_derived_tensor_product (φ : U ⟶ X) :
    Nonempty (Functor.uncurry.obj (tensor X) ⋙ pull φ ≅
      (pull φ).prod (pull φ) ⋙ Functor.uncurry.obj (tensor U)) :=
  DCAG.AlgebraicSpace.nonempty_uncurry_tensor_comp_pull_iso φ

end EtaleFunctors

/-- **Lemma 2.4 (5)**, by `DCAG.AlgebraicSpace.exists_isAffine_isEtale_isSurjective`. -/
theorem lem_sites_local_affine_existence (hX : IsQuasiCompactSpace B S hS X.1) :
    ∃ (U : BigFppfOver B S hS) (f : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X),
      IsAffine ((BigFppfOver.toScheme B S hS).obj U) ∧ IsEtale B S hS f.hom ∧
        IsSurjective B S hS f.hom :=
  DCAG.AlgebraicSpace.exists_isAffine_isEtale_isSurjective hX

/-- **Lemma 2.4 (5)**, by `DCAG.AlgebraicSpace.isNoetherianRing_of_isEtale`. -/
theorem lem_sites_local_affine_noetherian_ring
    (hX : HasEtaleLocalProperty B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    (f : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X) (hf : IsEtale B S hS f.hom) :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj U, ⊤) :=
  DCAG.AlgebraicSpace.isNoetherianRing_of_isEtale hX f hf

/-- **Lemma 2.4 (5)**, by
`DCAG.AlgebraicSpace.isNoetherianSpace_of_isEtale_of_isQuasiCompactSpace`. -/
theorem lem_sites_local_affine (hX : IsNoetherianSpace X)
    {Y : AlgebraicSpaces B S hS} (hY : IsQuasiCompactSpace B S hS Y.1)
    (hY' : IsQuasiSeparatedSpace Y) (s : Y ⟶ X) (hs : IsEtale B S hS s.hom) :
    IsNoetherianSpace Y :=
  DCAG.AlgebraicSpace.isNoetherianSpace_of_isEtale_of_isQuasiCompactSpace hX hY hY' s hs

section FlatPullback

variable {X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.10 (1)**, by `DCAG.AlgebraicSpace.shortExact_map_modulePullback`. -/
theorem lem_preliminaries_flat_pullback_exact_exactness {g : X' ⟶ X} (hg : IsFlatHom g)
    {E : ShortComplex (Space.Modules.{u, u} B S hS X.1 X.2)} (hE : E.ShortExact) :
    (E.map (modulePullback B S hS g)).ShortExact :=
  DCAG.AlgebraicSpace.shortExact_map_modulePullback hg hE

/-- **Lemma 2.10 (1)**, by `DCAG.AlgebraicSpace.nonempty_singleFunctor_comp_pull_iso`. -/
theorem lem_preliminaries_flat_pullback_exact_modules {g : X' ⟶ X} (hg : IsFlatHom g) (n : ℤ) :
    Nonempty (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) n ⋙ pull g ≅
      modulePullback B S hS g ⋙
        DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X'.1 X'.2) n) :=
  DCAG.AlgebraicSpace.nonempty_singleFunctor_comp_pull_iso hg n

/-- **Lemma 2.10 (1)**, by `DCAG.AlgebraicSpace.nonempty_pull_comp_homologyFunctor_iso`. -/
theorem lem_preliminaries_flat_pullback_exact_cohomology_sheaves {g : X' ⟶ X} (hg : IsFlatHom g)
    (i : ℤ) :
    Nonempty (pull g ⋙ DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X'.1 X'.2) i ≅
      DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i ⋙
        modulePullback B S hS g) :=
  DCAG.AlgebraicSpace.nonempty_pull_comp_homologyFunctor_iso hg i

/-- **Lemma 2.10 (1)**, by `DCAG.AlgebraicSpace.isLE_and_isGE_pull_of_isFlatHom`. -/
theorem lem_preliminaries_flat_pullback_exact {g : X' ⟶ X} (hg : IsFlatHom g) {E : D B S hS X}
    (hE : Dqc X E) (n : ℤ) :
    Dqc X' ((pull g).obj E) ∧ (E.IsLE n → ((pull g).obj E).IsLE n) ∧
      (E.IsGE n → ((pull g).obj E).IsGE n) :=
  DCAG.AlgebraicSpace.isLE_and_isGE_pull_of_isFlatHom hg hE n

/-- **Lemma 2.10 (2)**, by
`DCAG.AlgebraicSpace.isCoherent_modulePullback_of_isLocallyNoetherian`. -/
theorem lem_preliminaries_flat_pullback_coh_modules (g : X' ⟶ X)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {F : Space.Modules.{u, u} B S hS X.1 X.2} (hF : IsCoherent B S hS X.1 X.2 F) :
    IsCoherent B S hS X'.1 X'.2 ((modulePullback B S hS g).obj F) :=
  DCAG.AlgebraicSpace.isCoherent_modulePullback_of_isLocallyNoetherian g hX' hF

/-- **Lemma 2.10 (2)**, by `DCAG.AlgebraicSpace.dminusCoh_pull_of_isFlatHom`. -/
theorem lem_preliminaries_flat_pullback_coh_bounded_above {g : X' ⟶ X} (hg : IsFlatHom g)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)) :
    DminusCoh X ≤ (DminusCoh X').inverseImage (pull g) :=
  DCAG.AlgebraicSpace.dminusCoh_pull_of_isFlatHom hg hX'

/-- **Lemma 2.10 (2)**, by `DCAG.AlgebraicSpace.boundedCoh_and_supp_pull_of_isFlatHom`. -/
theorem lem_preliminaries_flat_pullback_coh {g : X' ⟶ X} (hg : IsFlatHom g)
    (hX' : HasEtaleLocalProperty B S hS X'.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V))
    {T : Set (Pts X)} {E : D B S hS X} (hE : DerivedCategoryB.derivedCategoryBBounded (coh X) E)
    (hT : supp X E ⊆ T) :
    (DerivedCategoryB.derivedCategoryBBounded (coh X')).inverseImage (pull g) E ∧
      supp X' ((pull g).obj E) ⊆ ptsMap g ⁻¹' T :=
  DCAG.AlgebraicSpace.boundedCoh_and_supp_pull_of_isFlatHom hg hX' hE hT

end FlatPullback

section RegularCompletion

open IsLocalRing

/-- **Lemma 2.19**, by
`DCAG.AlgebraicSpace.isRegularSpace_and_isNoetherianSpace_of_isPullback`. -/
theorem lem_regular_completion
    {R R' : Type u} [CommRing R] [CommRing R'] [IsLocalRing R] [IsLocalRing R'] [Algebra R R']
    [IsLocalHom (algebraMap R R')] [Module.Flat R R']
    [Algebra.IsSeparable (ResidueField R) (ResidueField R')] [IsNoetherianRing R]
    [IsNoetherianRing R'] (h : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R')
    {T T' : BigFppfOver B S hS} (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    (e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of R')) (i : T' ⟶ T)
    (hi : (BigFppfOver.toScheme B S hS).map i ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    {Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ Space.yonedaSpace B S hS T} {g : Y' ⟶ Y}
    {f' : Y' ⟶ Space.yonedaSpace B S hS T'} (sq : IsPullback g f' f (representedSpaceMap B S hS i))
    (hf : IsProperHom f) (hY : IsRegularSpace Y) :
    IsRegularSpace Y' ∧ IsNoetherianSpace Y' :=
  DCAG.AlgebraicSpace.isRegularSpace_and_isNoetherianSpace_of_isPullback h e e' i hi sq
    hf hY

/-- **Lemma 2.19**, by `AdicCompletion.isSeparable_residueField`. -/
theorem lem_regular_completion_example (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    Algebra.IsSeparable (ResidueField R) (ResidueField (AdicCompletion (maximalIdeal R) R)) :=
  AdicCompletion.isSeparable_residueField R

end RegularCompletion

/-- **Lemma 2.21 (1)**, by `DCAG.AlgebraicSpace.isQuasiExcellentSpace_yonedaSpace_iff`. -/
theorem lem_spaces_qe_scheme (T : BigFppfOver B S hS) :
    IsQuasiExcellentSpace (AlgebraicGeometry.yonedaSpace B S hS T) ↔
      IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj T) :=
  DCAG.AlgebraicSpace.isQuasiExcellentSpace_yonedaSpace_iff T

/-- **Lemma 2.21 (2)**, by
`DCAG.AlgebraicSpace.IsQuasiExcellentSpace.isQuasiExcellentScheme_and_stalk`. -/
theorem lem_spaces_qe_etale {X : AlgebraicSpaces B S hS}
    (h : IsQuasiExcellentSpace X) {U : BigFppfOver B S hS}
    (a : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X)
    (ha : IsEtale B S hS a.hom) :
    IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj U) ∧
      ∀ u : (BigFppfOver.toScheme B S hS).obj U,
        IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
          IsQuasiExcellent (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) :=
  DCAG.AlgebraicSpace.IsQuasiExcellentSpace.isQuasiExcellentScheme_and_stalk h a ha

section ZariskiSite

open AlgebraicGeometry.BigFppfOver DCAG.DerivedTensor.RingedSite DerivedCategory.TStructure
open Opposite

variable (T : BigFppfOver B S hS)

/-- **Lemma 2.5 (1)**, by
`DCAG.AlgebraicSpace.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit`. -/
theorem lem_sites_comparison_equivalence :
    IsEquivalenceOn (DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T))
        (Dqc (schemeSpace T)) (schemeAssociated T) ∧
      (∀ E, Dqc (schemeSpace T) E → DCAG.Duality.derivedQuasiCoherent
        ((toScheme B S hS).obj T) ((schemeRestriction T).obj E)) ∧
      (∀ E, DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) E →
        IsIso ((schemeAssociatedAdjunction T).unit.app E)) ∧
      ∀ E, Dqc (schemeSpace T) E → IsIso ((schemeAssociatedAdjunction T).counit.app E) :=
  DCAG.AlgebraicSpace.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit T

/-- **Lemma 2.5 (1)**, by
`DCAG.AlgebraicSpace.nonempty_schemeAssociated_comp_homologyFunctor_iso`. -/
theorem lem_sites_comparison_equivalence_cohomology_sheaves (i : ℤ) :
    Nonempty (schemeAssociated T ⋙ DerivedCategory.homologyFunctor
        (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS (schemeSpace T))) i ≅
      DerivedCategory.homologyFunctor ((toScheme B S hS).obj T).Modules i ⋙
        schemeAssociatedModule T) :=
  DCAG.AlgebraicSpace.nonempty_schemeAssociated_comp_homologyFunctor_iso T i

/-- **Lemma 2.5 (1)**, by
`DCAG.AlgebraicSpace.nonempty_uncurry_tensor_comp_schemeAssociated_iso`. -/
theorem lem_sites_comparison_equivalence_derived_tensor_products :
    Nonempty (Functor.uncurry.obj (derivedTensorProductFunctor
          ((toScheme B S hS).obj T).toRingedSpace.sheaf) ⋙ schemeAssociated T ≅
      (schemeAssociated T).prod (schemeAssociated T) ⋙
        Functor.uncurry.obj (tensor (schemeSpace T))) :=
  DCAG.AlgebraicSpace.nonempty_uncurry_tensor_comp_schemeAssociated_iso T

/-- **Lemma 2.5 (1)**, by
`DCAG.AlgebraicSpace.nonempty_truncation_comp_schemeAssociated_iso`. -/
theorem lem_sites_comparison_equivalence_truncations (n : ℤ) :
    Nonempty (t.truncLE n ⋙ schemeAssociated T ≅ schemeAssociated T ⋙ t.truncLE n) ∧
      Nonempty (t.truncGE n ⋙ schemeAssociated T ≅ schemeAssociated T ⋙ t.truncGE n) :=
  DCAG.AlgebraicSpace.nonempty_truncation_comp_schemeAssociated_iso T n

/-- **Lemma 2.5 (1)**, by
`DCAG.AlgebraicSpace.nonempty_cohomology_schemeAssociated_linearEquiv`. -/
theorem lem_sites_comparison_equivalence_cohomology_groups
    (E : DerivedCategory ((toScheme B S hS).obj T).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj T) E) (i : ℤ) :
    letI : Linear Γ((toScheme B S hS).obj T, ⊤)
        (Scheme.Modules.Sheaves ((toScheme B S hS).obj T)) :=
      modulesLinear _ (Over.mk ((toScheme B S hS).map (𝟙 T) ≫ ((toScheme B S hS).obj T).toSpecΓ))
    letI := modulesLinearOver Γ((toScheme B S hS).obj T, ⊤) ((toScheme B S hS).obj T).toSpecΓ
      (schemeSpaceMap (𝟙 T))
    Nonempty ((Scheme.Modules.structureSheaf ((toScheme B S hS).obj T) ⟶ E⟦i⟧)
      ≃ₗ[Γ((toScheme B S hS).obj T, ⊤)]
        (structureObj (schemeSpace T) ⟶ ((schemeAssociated T).obj E)⟦i⟧)) :=
  DCAG.AlgebraicSpace.nonempty_cohomology_schemeAssociated_linearEquiv T E hE i

/-- **Lemma 2.5 (2)**, by
`DCAG.AlgebraicSpace.isEquivalenceOn_qcoh_and_isIso_unit_and_isIso_counit`. -/
theorem lem_sites_comparison_modules :
    IsEquivalenceOn (SheafOfModules.isQuasicoherent ((toScheme B S hS).obj T).ringCatSheaf)
        (qcoh (schemeSpace T)) (schemeAssociatedModule T) ∧
      (∀ M, qcoh (schemeSpace T) M → ((schemeRestrictionModule T).obj M).IsQuasicoherent) ∧
      (∀ F : ((toScheme B S hS).obj T).Modules, F.IsQuasicoherent →
        IsIso ((schemeAssociatedModuleAdjunction T).unit.app F)) ∧
      ∀ M, qcoh (schemeSpace T) M → IsIso ((schemeAssociatedModuleAdjunction T).counit.app M) :=
  DCAG.AlgebraicSpace.isEquivalenceOn_qcoh_and_isIso_unit_and_isIso_counit T

/-- **Lemma 2.5 (2)**, by
`DCAG.AlgebraicSpace.exists_schemeAssociatedModule_sections_iso`. -/
theorem lem_sites_comparison_modules_sections (F : ((toScheme B S hS).obj T).Modules)
    [F.IsQuasicoherent] :
    ∃ e : ∀ (V : BigFppfOver B S hS) (φ : V ⟶ T) (hφ : Etale ((toScheme B S hS).map φ)),
      ((schemeAssociatedModule T).obj F).val.presheaf.obj (op (etaleSiteObject φ hφ)) ≅
        Γ((Scheme.Modules.pullback ((toScheme B S hS).map φ)).obj F, ⊤),
      (∀ (V V' : BigFppfOver B S hS) (φ : V ⟶ T) (φ' : V' ⟶ T)
        (hφ : Etale ((toScheme B S hS).map φ)) (hφ' : Etale ((toScheme B S hS).map φ'))
        (g : V' ⟶ V) (hg : g ≫ φ = φ'),
        ((schemeAssociatedModule T).obj F).val.presheaf.map (etaleSiteHom hφ hφ' g hg).op ≫
            (e V' φ' hφ').hom =
          (e V φ hφ).hom ≫ pullbackSectionsRestriction F g hg) ∧
      ∀ (V : BigFppfOver B S hS) (φ : V ⟶ T) (hφ : Etale ((toScheme B S hS).map φ))
        (r : Γ((toScheme B S hS).obj V, ⊤))
        (x : ((schemeAssociatedModule T).obj F).val.obj (op (etaleSiteObject φ hφ))),
        (e V φ hφ).hom (etaleSiteObjectFunctions φ hφ r • x) = r • (e V φ hφ).hom x :=
  DCAG.AlgebraicSpace.exists_schemeAssociatedModule_sections_iso T F

/-- **Lemma 2.5 (2)**, by `DCAG.AlgebraicSpace.isEquivalenceOn_dminusCoh_and_boundedCoh`. -/
theorem lem_sites_comparison_modules_complexes [IsLocallyNoetherian ((toScheme B S hS).obj T)] :
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBMinus
        fun F : ((toScheme B S hS).obj T).Modules ↦ F.IsCoherent)
      (DminusCoh (schemeSpace T)) (schemeAssociated T) ∧
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBBounded
        fun F : ((toScheme B S hS).obj T).Modules ↦ F.IsCoherent)
      (DerivedCategoryB.derivedCategoryBBounded (coh (schemeSpace T))) (schemeAssociated T) :=
  DCAG.AlgebraicSpace.isEquivalenceOn_dminusCoh_and_boundedCoh T

/-- **Lemma 2.5 (2)**, by
`DCAG.AlgebraicSpace.isCoherent_iff_coh_schemeAssociatedModule`. -/
theorem lem_sites_comparison_modules_coherence [IsLocallyNoetherian ((toScheme B S hS).obj T)]
    (F : ((toScheme B S hS).obj T).Modules)
    (hF : F.IsQuasicoherent) :
    F.IsCoherent ↔ coh (schemeSpace T) ((schemeAssociatedModule T).obj F) :=
  DCAG.AlgebraicSpace.isCoherent_iff_coh_schemeAssociatedModule T F hF

variable {Y X : BigFppfOver B S hS} (f : Y ⟶ X)

/-- **Lemma 2.5 (3)**, by `DCAG.AlgebraicSpace.nonempty_schemeAssociated_comp_pull_iso`. -/
theorem lem_sites_comparison_morphisms_derived_pullbacks :
    Nonempty (schemeAssociated X ⋙ pull (schemeSpaceMap f) ≅
      Scheme.Modules.derivedPullback ((toScheme B S hS).map f) ⋙ schemeAssociated Y) :=
  DCAG.AlgebraicSpace.nonempty_schemeAssociated_comp_pull_iso f

/-- **Lemma 2.5 (3)**, by `DCAG.AlgebraicSpace.isZero_derivedPullback_iff_supp_subset`. -/
theorem lem_sites_comparison_morphisms_supports (U : ((toScheme B S hS).obj X).Opens)
    (E : DerivedCategory ((toScheme B S hS).obj X).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj X) E) :
    IsZero ((Scheme.Modules.derivedPullback U.ι).obj E) ↔
      supp (schemeSpace X) ((schemeAssociated X).obj E) ⊆
        schemePointsHomeomorph B S hS X ⁻¹' (U : Set ((toScheme B S hS).obj X))ᶜ :=
  DCAG.AlgebraicSpace.isZero_derivedPullback_iff_supp_subset U E hE

/-- **Lemma 2.5 (3)**, by
`DCAG.AlgebraicSpace.isIso_schemeAssociatedPushMap_app_and_unit`. -/
theorem lem_sites_comparison_morphisms [QuasiCompact ((toScheme B S hS).map f)]
    [QuasiSeparated ((toScheme B S hS).map f)] :
    (∀ E, DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj Y) E →
      IsIso ((schemeAssociatedPushMap f).app E)) ∧
    ∀ E, (schemeAssociated X).map ((Scheme.Modules.derivedPullbackPushforwardAdjunction
          ((toScheme B S hS).map f)).unit.app E) ≫ (schemeAssociatedPushMap f).app
            ((Scheme.Modules.derivedPullback ((toScheme B S hS).map f)).obj E) =
      (pullPushAdj (schemeSpaceMap f)).unit.app ((schemeAssociated X).obj E) ≫
        (push (schemeSpaceMap f)).map ((schemeAssociatedPullIso f).hom.app E) :=
  DCAG.AlgebraicSpace.isIso_schemeAssociatedPushMap_app_and_unit f

/-- **Lemma 2.5 (3)**, by
`DCAG.AlgebraicSpace.isIso_unit_app_iff_isIso_unit_app_schemeAssociated`. -/
theorem lem_sites_comparison_morphisms_units
    [QuasiCompact ((toScheme B S hS).map f)] [QuasiSeparated ((toScheme B S hS).map f)]
    (E : DerivedCategory ((toScheme B S hS).obj X).Modules)
    (hE : DCAG.Duality.derivedQuasiCoherent ((toScheme B S hS).obj X) E) :
    IsIso ((Scheme.Modules.derivedPullbackPushforwardAdjunction
        ((toScheme B S hS).map f)).unit.app E) ↔
      IsIso ((pullPushAdj (schemeSpaceMap f)).unit.app ((schemeAssociated X).obj E)) :=
  DCAG.AlgebraicSpace.isIso_unit_app_iff_isIso_unit_app_schemeAssociated f E hE

/-- **Lemma 2.5 (3)**, by `DCAG.AlgebraicSpace.isIso_schemeStructureUnit_iff`. -/
theorem lem_sites_comparison_morphisms_structure_sheaves
    [QuasiCompact ((toScheme B S hS).map f)] [QuasiSeparated ((toScheme B S hS).map f)] :
    IsIso (schemeStructureUnit ((toScheme B S hS).map f)) ↔
      IsIso (structureUnit (schemeSpaceMap f)) :=
  DCAG.AlgebraicSpace.isIso_schemeStructureUnit_iff f

end ZariskiSite

section AffineScheme

open AlgebraicGeometry.BigFppfOver DCAG.AlgebraicSpace.Affine

variable (U : BigFppfOver B S hS) [IsAffine ((toScheme B S hS).obj U)]

/-- **Lemma 2.6 (1)**, by
`DCAG.AlgebraicSpace.Affine.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit`. -/
theorem lem_sites_affine_equivalence :
    IsEquivalenceOn ⊤ (Dqc (space U)) (derivedAssociated U) ∧
      (∀ M, IsIso ((derivedAssociatedAdjunction U).unit.app M)) ∧
      ∀ E, Dqc (space U) E → IsIso ((derivedAssociatedAdjunction U).counit.app E) :=
  DCAG.AlgebraicSpace.Affine.isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U

/-- **Lemma 2.6 (1)**, by `DCAG.AlgebraicSpace.Affine.nonempty_derivedAssociated_iso`. -/
theorem lem_sites_affine_equivalence_functor :
    Nonempty (derivedAssociated U ≅
      (tilde.functor Γ((toScheme B S hS).obj U, ⊤)).mapDerivedCategory ⋙
        Scheme.Modules.derivedPullback ((toScheme B S hS).obj U).isoSpec.hom ⋙
          schemeAssociated U) :=
  DCAG.AlgebraicSpace.Affine.nonempty_derivedAssociated_iso U

/-- **Lemma 2.6 (1)**, by
`DCAG.AlgebraicSpace.Affine.nonempty_tensor_comp_derivedAssociated_iso`. -/
theorem lem_sites_affine_equivalence_derived_tensor_products :
    Nonempty ((CochainComplex.DerivedTensor.canonicalDerivedTensorProduct
          Γ((toScheme B S hS).obj U, ⊤)).tensor ⋙
        (Functor.whiskeringRight _ _ _).obj (derivedAssociated U) ≅
      derivedAssociated U ⋙ tensor (space U) ⋙
        (Functor.whiskeringLeft _ _ _).obj (derivedAssociated U)) :=
  DCAG.AlgebraicSpace.Affine.nonempty_tensor_comp_derivedAssociated_iso U

/-- **Lemma 2.6 (1)**, by `DCAG.AlgebraicSpace.Affine.nonempty_homology_iso`. -/
theorem lem_sites_affine_equivalence_cohomology
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E) (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ i).obj M ≅
        (DerivedCategory.homologyFunctor _ i).obj ((derivedSections U).obj E)) ∧
      Nonempty ((structureObj (space U) ⟶ E⟦i⟧) ≃+
        (DerivedCategory.homologyFunctor (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj
          M) ∧
      Nonempty ((DerivedCategory.homologyFunctor _ i).obj ((derivedSections U).obj E) ≅
        (sections U).obj ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj E)) ∧
      Nonempty ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj E ≅
        (associated U).obj ((DerivedCategory.homologyFunctor _ i).obj M)) :=
  DCAG.AlgebraicSpace.Affine.nonempty_homology_iso U e i

/-- **Lemma 2.6 (1)**, by `DCAG.AlgebraicSpace.Affine.subsingleton_cohomology_of_pos`. -/
theorem lem_sites_affine_equivalence_vanishing (F : Space.Modules.{u, u} B S hS (space U).1
    (space U).2)
    (hF : F.IsQuasicoherentOnSite) {i : ℤ} (hi : 0 < i) :
    Subsingleton (structureObj (space U) ⟶
      ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS (space U).1 (space U).2) 0).obj F)⟦i⟧) :=
  DCAG.AlgebraicSpace.Affine.subsingleton_cohomology_of_pos U F hF hi

/-- **Lemma 2.6 (2)**, by
`DCAG.AlgebraicSpace.Affine.isEquivalenceOn_boundedCoh_and_dminusCoh`. -/
theorem lem_sites_affine_coherent
    [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)] :
    IsEquivalenceOn (DerivedCategoryB.derivedCategoryBBounded
        fun N : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) ↦
          Module.Finite Γ((toScheme B S hS).obj U, ⊤) N)
      (DerivedCategoryB.derivedCategoryBBounded (coh (space U))) (derivedAssociated U) ∧
    IsEquivalenceOn (fun M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ↦
        DCAG.PseudoCoherence.IsPseudoCoherent M)
      (DminusCoh (space U)) (derivedAssociated U) :=
  DCAG.AlgebraicSpace.Affine.isEquivalenceOn_boundedCoh_and_dminusCoh U

/-- **Lemma 2.6 (3)**, by `DCAG.AlgebraicSpace.Affine.supp_subset_zeroLocusPoints_iff`. -/
theorem lem_sites_affine_support (I : Ideal Γ((toScheme B S hS).obj U, ⊤)) (hI : I.FG)
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E) :
    supp (space U) E ⊆ zeroLocusPoints U I ↔
      ∀ (i : ℤ) (x : (DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M),
        ∃ n : ℕ, ∀ a ∈ I ^ n, a • x = 0 :=
  DCAG.AlgebraicSpace.Affine.supp_subset_zeroLocusPoints_iff U I hI e

/-- **Lemma 2.6 (3)**, by
`DCAG.AlgebraicSpace.Affine.supp_subset_zeroLocusPoints_maximalIdeal_iff`. -/
theorem lem_sites_affine_support_finite_length
    [IsNoetherianRing Γ((toScheme B S hS).obj U, ⊤)] [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)]
    {M : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))} {E : D B S hS (space U)}
    (e : (derivedAssociated U).obj M ≅ E)
    (hE : DerivedCategoryB.derivedCategoryBBounded (coh (space U)) E) :
    supp (space U) E ⊆
        zeroLocusPoints U (IsLocalRing.maximalIdeal Γ((toScheme B S hS).obj U, ⊤)) ↔
      ∀ i : ℤ, IsFiniteLength Γ((toScheme B S hS).obj U, ⊤) ((DerivedCategory.homologyFunctor
        (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) i).obj M) :=
  DCAG.AlgebraicSpace.Affine.supp_subset_zeroLocusPoints_maximalIdeal_iff U e hE

variable {U' U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsAffine ((toScheme B S hS).obj U')] (g : U' ⟶ U)

/-- **Lemma 2.6 (4)**, by
`DCAG.AlgebraicSpace.Affine.nonempty_derivedAssociated_comp_pull_iso_and_comp_push_iso`. -/
theorem lem_sites_affine_morphism_functors :
    Nonempty (derivedAssociated U ⋙ pull (schemeSpaceMap g) ≅
        derivedExtendScalars g ⋙ derivedAssociated U') ∧
      Nonempty (derivedRestrictScalars g ⋙ derivedAssociated U ≅
        derivedAssociated U' ⋙ push (schemeSpaceMap g)) :=
  DCAG.AlgebraicSpace.Affine.nonempty_derivedAssociated_comp_pull_iso_and_comp_push_iso
    g

/-- **Lemma 2.6 (4)**, by
`DCAG.AlgebraicSpace.Affine.isIso_derivedAssociatedPushMap_and_unit_and_counit`. -/
theorem lem_sites_affine_morphism :
    IsIso (derivedAssociatedPushMap g) ∧
      (∀ M, (derivedAssociated U).map ((derivedExtendRestrictScalarsAdj g).unit.app M) ≫
          (derivedAssociatedPushMap g).app ((derivedExtendScalars g).obj M) =
        (pullPushAdj (schemeSpaceMap g)).unit.app ((derivedAssociated U).obj M) ≫
          (push (schemeSpaceMap g)).map ((derivedAssociatedPullIso g).hom.app M)) ∧
      ∀ N, (derivedAssociatedPullIso g).hom.app ((derivedRestrictScalars g).obj N) ≫
          (derivedAssociated U').map ((derivedExtendRestrictScalarsAdj g).counit.app N) =
        (pull (schemeSpaceMap g)).map ((derivedAssociatedPushMap g).app N) ≫
          (pullPushAdj (schemeSpaceMap g)).counit.app ((derivedAssociated U').obj N) :=
  DCAG.AlgebraicSpace.Affine.isIso_derivedAssociatedPushMap_and_unit_and_counit g

/-- **Lemma 2.6 (5)**, by
`DCAG.AlgebraicSpace.Affine.nonempty_push_iso_and_cohomology_iso`. -/
theorem lem_sites_affine_global
    (U : BigFppfOver B S hS)
    [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS} (f : Y ⟶ space U)
    (hqc : IsQuasiCompact B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    (E : D B S hS Y) (hE : Dqc Y E) :
    Nonempty ((derivedAssociated U).obj ((derivedGlobalSections U f).obj E) ≅ (push f).obj E) ∧
      ∀ i : ℤ,
        Nonempty ((structureObj Y ⟶ E⟦i⟧) ≃+ (sections U).obj ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj ((push f).obj E))) ∧
        Nonempty ((DerivedCategory.homologyFunctor _ i).obj ((derivedGlobalSections U f).obj E) ≅
          (sections U).obj ((DerivedCategory.homologyFunctor
            (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj ((push f).obj E))) :=
  DCAG.AlgebraicSpace.Affine.nonempty_push_iso_and_cohomology_iso U f hqc hqs E hE

end AffineScheme

section ZariskiQuotient

open AlgebraicGeometry.BigFppfOver

variable {Y X : BigFppfOver B S hS} (f : Y ⟶ X)
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj Y)]
  [AlgebraicGeometry.IsNoetherian ((toScheme B S hS).obj X)]
  [AlgebraicGeometry.IsProper ((toScheme B S hS).map f)]
  (T : TopologicalSpace.Closeds ((toScheme B S hS).obj X))

/-- **Lemma 2.14**, by `DCAG.DirectImageLocalization.schemeQuotientPushIso`. -/
theorem lem_spaces_unit_sites_functor : (schemeQuotientPush f T).IsTriangulated ∧
    Nonempty ((schemeSupportedKernel f T).trW.Q ⋙ schemeQuotientPush f T ≅
      schemeSupportedPush f T) :=
  ⟨inferInstance, ⟨schemeQuotientPushIso f T⟩⟩

/-- **Lemma 2.14**, by
`DCAG.DirectImageLocalization.schemeQuotientPush_iff_quotientPush`. -/
theorem lem_spaces_unit_sites :
    ∃ (hX : IsNoetherianSpace (schemeSpace X)) (hf : IsProperHom (schemeSpaceMap f))
      (hT : IsClosed (closedPts X T)),
    let Φ := quotientPush (schemeSpaceMap f) hX hf hT
    ((schemeQuotientPush f T).Full ↔ Φ.Full) ∧ ((schemeQuotientPush f T).Faithful ↔ Φ.Faithful) ∧
      ((schemeQuotientPush f T).EssSurj ↔ Φ.EssSurj) ∧
      ((schemeQuotientPush f T).HasRetractDenseImage ↔ Φ.HasRetractDenseImage) := by
  exact ⟨_, _, _, DCAG.DirectImageLocalization.schemeQuotientPush_iff_quotientPush f T⟩

end ZariskiQuotient

section HomBaseChange

open AlgebraicGeometry.BigFppfOver
open TensorProduct

variable {U U' : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  [IsAffine ((toScheme B S hS).obj U')] {Y Y' : AlgebraicSpaces B S hS} (g : U' ⟶ U)
  (f : Y ⟶ Affine.space U) (f' : Y' ⟶ Affine.space U') (q : Y' ⟶ Y)

/-- **Lemma 2.15 (1)**, by
`DCAG.DirectImageLocalization.exists_linearEquiv_tensor_hom_pull`. -/
theorem lem_limits_flat (hY : IsNoetherianSpace Y)
    (hρ : (representedAffineCommRingCatHom B S hS g).hom.Flat)
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) :
    letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
    letI := linear f
    letI := linear f'
    ∃ e : Γ((toScheme B S hS).obj U', ⊤) ⊗[Γ((toScheme B S hS).obj U, ⊤)] (A ⟶ C)
        ≃ₗ[Γ((toScheme B S hS).obj U', ⊤)] ((pull q).obj A ⟶ (pull q).obj C),
      ∀ r φ, e (r ⊗ₜ φ) = r • (pull q).map φ :=
  DCAG.DirectImageLocalization.exists_linearEquiv_tensor_hom_pull g f f' q hY hρ sq hA
    hC hC'

variable {g f f' q}

/-- **Lemma 2.15 (2)**, by `DCAG.DirectImageLocalization.exists_isLocalizedModule_pull`. -/
theorem lem_limits_hom (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) :
    letI := linear f
    letI := linear f'
    letI := Module.compHom ((pull q).obj A ⟶ (pull q).obj C)
      (representedAffineCommRingCatHom B S hS g).hom
    ∃ ℓ : (A ⟶ C) →ₗ[Γ((toScheme B S hS).obj U, ⊤)] ((pull q).obj A ⟶ (pull q).obj C),
      (∀ φ, ℓ φ = (pull q).map φ) ∧ IsLocalizedModule M ℓ :=
  DCAG.DirectImageLocalization.exists_isLocalizedModule_pull hY M hM sq hA hC hC'

/-- **Lemma 2.15 (2)**, by `DCAG.DirectImageLocalization.exists_smul_eq_pull_map`. -/
theorem lem_limits_hom_surjectivity (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C)
    (ψ : (pull q).obj A ⟶ (pull q).obj C) :
    letI := linear f'
    ∃ u ∈ M, ∃ φ : A ⟶ C,
      (representedAffineCommRingCatHom B S hS g).hom u • ψ = (pull q).map φ :=
  DCAG.DirectImageLocalization.exists_smul_eq_pull_map hY M hM sq hA hC hC' ψ

/-- **Lemma 2.15 (2)**, by
`DCAG.DirectImageLocalization.exists_smul_eq_zero_of_pull_map_eq_zero`. -/
theorem lem_limits_hom_injectivity (hY : IsNoetherianSpace Y)
    (M : Submonoid Γ((toScheme B S hS).obj U, ⊤))
    (hM : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization M Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) {A C : D B S hS Y} (hA : DminusCoh Y A)
    (hC : Dqc Y C) (hC' : DerivedCategoryB.IsBoundedBelow C) {φ : A ⟶ C}
    (hφ : (pull q).map φ = 0) :
    letI := linear f
    ∃ s ∈ M, s • φ = 0 :=
  DCAG.DirectImageLocalization.exists_smul_eq_zero_of_pull_map_eq_zero hY M hM sq hA hC
    hC' hφ

/-- **Lemma 2.15 (2)**, by
`DCAG.DirectImageLocalization.isOpenImmersion_and_range_of_isLocalizationAway`. -/
theorem lem_limits_hom_open_subspace (s : Γ((toScheme B S hS).obj U, ⊤))
    (h : letI := (representedAffineCommRingCatHom B S hS g).hom.toAlgebra
      IsLocalization.Away s Γ((toScheme B S hS).obj U', ⊤))
    (sq : IsPullback q f' f (representedSpaceMap B S hS g)) :
    IsOpenImmersion B S hS q.hom ∧
      Set.range (ptsMap q) = ptsMap f ⁻¹' (Affine.zeroLocusPoints U (Ideal.span {s}))ᶜ :=
  DCAG.DirectImageLocalization.isOpenImmersion_and_range_of_isLocalizationAway s h sq

end HomBaseChange

section Limits

open AlgebraicGeometry.BigFppfOver CategoryTheory.PullbackData

variable {U : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS}

/-- **Lemma 2.15 (3) (a)**, by
`DCAG.DirectImageLocalization.isColim_above_baseChangeSystem`. -/
theorem lem_limits_descent_hom [IsAffine ((toScheme B S hS).obj U)]
    [IsLocallyNoetherian ((toScheme B S hS).obj U)] {J : Type*} [Preorder J]
    [IsDirectedOrder J] (T : LimitSystem U J)
    (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
    [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
    [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
    [IsAffine ((toScheme B S hS).obj T.limit)]
    (hT : DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hflat : ∀ i j (h : i ≤ j), (representedAffineCommRingCatHom B S hS (T.transition h)).hom.Flat)
    (hY : IsNoetherianSpace Y) (f : Y ⟶ Affine.space U) (hf : IsFiniteType B S hS f.hom) (i : J)
    {A C : D B S hS ((baseChangeSystem f T).stage i)} (hA : DbCoh _ A) (hC : DbCoh _ C) :
    ((baseChangeSystem f T).above i).IsColim
      (DerivedPullbackComposition.canonical B S hS).toPullbackData A C :=
  DCAG.DirectImageLocalization.isColim_above_baseChangeSystem T hT₀ hT hflat hY f hf i
    hA hC

/-- **Lemma 2.15 (3) (b)**, by
`DCAG.DirectImageLocalization.exists_iso_modulePullback_baseChangeSystem_proj`. -/
theorem lem_limits_descent_module {J : Type u} [Preorder J] [IsDirectedOrder J] [Nonempty J]
    (T : LimitSystem U J) (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
    [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))] [IsAffine ((toScheme B S hS).obj T.limit)]
    (f : Y ⟶ Affine.space U) [IsAffine ((toScheme B S hS).obj U)]
    [IsLocallyNoetherian ((toScheme B S hS).obj U)]
    [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
    [IsLocallyNoetherian ((toScheme B S hS).obj T.limit)]
    (hT : DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hY : IsNoetherianSpace Y) (hf : IsFiniteType B S hS f.hom)
    {F : Space.Modules.{u, u} B S hS (baseChangeSystem f T).limit.1 (baseChangeSystem f T).limit.2}
    (hF : coh _ F) :
    ∃ (j : J) (G : Space.Modules.{u, u} B S hS ((baseChangeSystem f T).stage j).1
      ((baseChangeSystem f T).stage j).2), coh _ G ∧
        Nonempty (F ≅ (modulePullback B S hS ((baseChangeSystem f T).proj j)).obj G) :=
  DCAG.DirectImageLocalization.exists_iso_modulePullback_baseChangeSystem_proj T hT₀ f
    hT hY hf hF

/-- **Lemma 2.15 (3) (c)**, by
`DCAG.DirectImageLocalization.exists_iso_pull_baseChangeSystem_proj`. -/
theorem lem_limits_descent_object {J : Type u} [Preorder J] [Nonempty J] [IsDirectedOrder J]
    [IsAffine ((toScheme B S hS).obj U)] [IsLocallyNoetherian ((toScheme B S hS).obj U)]
    (f : Y ⟶ Affine.space U) (T : LimitSystem U J) (hT₀ : ∀ j, T.transition (le_refl j) = 𝟙 _)
    [∀ j, IsAffine ((toScheme B S hS).obj (T.stage j))]
    [∀ j, IsLocallyNoetherian ((toScheme B S hS).obj (T.stage j))]
    [IsAffine ((toScheme B S hS).obj T.limit)]
    (hT : DCAG.IsStagesColimit
      (fun _ _ h x ↦ (representedAffineCommRingCatHom B S hS (T.transition h)).hom x)
      (fun j x ↦ (representedAffineCommRingCatHom B S hS (T.proj j)).hom x))
    (hflat : ∀ i j (h : i ≤ j), (representedAffineCommRingCatHom B S hS (T.transition h)).hom.Flat)
    (hY : IsNoetherianSpace Y) (hf : IsFiniteType B S hS f.hom)
    [IsLocallyNoetherian ((toScheme B S hS).obj T.limit)]
    {E : D B S hS (baseChangeSystem f T).limit} (hE : DbCoh _ E) :
    ∃ (j : J) (C : D B S hS ((baseChangeSystem f T).stage j)), DbCoh _ C ∧
      Nonempty (E ≅ (pull ((baseChangeSystem f T).proj j)).obj C) :=
  DCAG.DirectImageLocalization.exists_iso_pull_baseChangeSystem_proj f T hT₀ hT hflat hY
    hf hE

end Limits

section Koszul

open AlgebraicGeometry.BigFppfOver

variable {U : BigFppfOver B S hS} [IsAffine ((toScheme B S hS).obj U)]
  {Y' Y : AlgebraicSpaces B S hS} (g : Y' ⟶ Y) (f : Y ⟶ Affine.space U)

/-- **Lemma 2.16 (1)**, by `DCAG.DirectImageLocalization.dbCohSupported_koszul`. -/
theorem lem_koszul_split_coherence_and_supports (hY : IsNoetherianSpace Y) {C : D B S hS Y}
    (hC : DbCoh Y C)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {n : ℕ} (hn : 1 ≤ n) :
    DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x}))
        (((tensor Y).obj ((pullAffine f).obj
          (DerivedCategory.Koszul.obj (x.map (· ^ n))))).obj C) ∧
      DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x}))
        (((tensor Y).obj ((pullAffine f).obj
          (DerivedCategory.Koszul.dualObj (x.map (· ^ n))))).obj C) :=
  DCAG.DirectImageLocalization.dbCohSupported_koszul f hY hC x hn

/-- **Lemma 2.16 (1)**, by
`DCAG.DirectImageLocalization.exists_forall_isSplitMono_koszulι_and_isSplitEpi_koszulπ`. -/
theorem lem_koszul_split (hY : IsNoetherianSpace Y)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {C : D B S hS Y}
    (hC : DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x})) C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, IsSplitMono ((koszulι f (x.map (· ^ n))).app C) ∧
      IsSplitEpi ((koszulπ f (x.map (· ^ n))).app C) :=
  DCAG.DirectImageLocalization.exists_forall_isSplitMono_koszulι_and_isSplitEpi_koszulπ
    f hY x hC

/-- **Lemma 2.16 (2)**, by
`DCAG.DirectImageLocalization.exists_forall_splittings_and_factorizations`. -/
theorem lem_koszul_factor (hY : IsNoetherianSpace Y)
    (x : List Γ((toScheme B S hS).obj U, ⊤)) {C : D B S hS Y}
    (hC : DbCohSupported Y (ptsMap f ⁻¹' Affine.zeroLocusPoints U (Ideal.span {y | y ∈ x})) C) :
    ∃ n₀ : ℕ, ∀ n ≥ n₀, (IsSplitMono ((koszulι f (x.map (· ^ n))).app C) ∧
        IsSplitEpi ((koszulπ f (x.map (· ^ n))).app C)) ∧
      ∀ E : D B S hS Y, (∀ u : C ⟶ E, ∃ v, u = v ≫ (koszulπ f (x.map (· ^ n))).app E) ∧
        ∀ u : E ⟶ C, ∃ v, u = (koszulι f (x.map (· ^ n))).app E ≫ v :=
  DCAG.DirectImageLocalization.exists_forall_splittings_and_factorizations f hY x hC

/-- **Lemma 2.16 (3)**, by `DCAG.DirectImageLocalization.exists_iso_push_koszul`. -/
theorem lem_koszul_projection (hg : IsQuasiCompact B S hS g.hom)
    (hg' : IsQuasiSeparated B S hS g.hom) (x : List Γ((toScheme B S hS).obj U, ⊤)) :
    (∃ e : (Dqc Y').ι ⋙ (tensor Y').obj ((pullAffine (g ≫ f)).obj
          (DerivedCategory.Koszul.obj x)) ⋙ push g ≅
        (Dqc Y').ι ⋙ push g ⋙ (tensor Y).obj ((pullAffine f).obj (DerivedCategory.Koszul.obj x)),
      ∀ M, (push g).map ((koszulι (g ≫ f) x).app M.obj) ≫ e.hom.app M =
        (koszulι f x).app ((push g).obj M.obj)) ∧
    ∃ e : (Dqc Y').ι ⋙ (tensor Y').obj ((pullAffine (g ≫ f)).obj
          (DerivedCategory.Koszul.dualObj x)) ⋙ push g ≅
        (Dqc Y').ι ⋙ push g ⋙
          (tensor Y).obj ((pullAffine f).obj (DerivedCategory.Koszul.dualObj x)),
      ∀ M, e.hom.app M ≫ (koszulπ f x).app ((push g).obj M.obj) =
        (push g).map ((koszulπ (g ≫ f) x).app M.obj) :=
  DCAG.DirectImageLocalization.exists_iso_push_koszul g f hg hg' x

end Koszul

end

end

end Lan26m
