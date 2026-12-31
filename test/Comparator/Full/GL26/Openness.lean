/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Defs
import TopicsForDerivedCategoriesInGeometry.Perfectness.Defs
import TopicsForDerivedCategoriesInGeometry.Reflexivity.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TriangulatedCategories.WeakApproximability.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
import SchemeTheory.MorphismsOfSchemes.Proper.Projective
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedClassicalGenerator
import SchemeTheory.PropertiesOfSchemes.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineLineDirectImageFree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangeMap
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSubmodulePushforward
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedQuasicoherentDerived
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import SchemeTheory.Varieties.Curve.Defs
import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.FourierMukaiLocus
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.RelativelyPerfect
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.ResidueCube
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Locus.UnboundedCounterexample
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.PartnerSurjectivity
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Partners

/-!
# The openness of loci: the solution of the comparator for [GL26]

The statements of `preprints/Full/GL26.lean` on the openness of loci (Section 12), proved from the
library's tagged theorems.  This is a part of the solution module
`Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform DCAG.Openness DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Loci

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 12.2**, by `DCAG.Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq`. -/
theorem lem_independence_for_rep_with_ff_or_eq (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    (x y : Representative S') (hxy : x.point = y.point) :
    (FullyFaithfulOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ x.hom K) ↔
        FullyFaithfulOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ y.hom
          K)) ∧
      (IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ x.hom K)
        ↔
        IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ y.hom
          K)) :=
  have h := fun equiv ↦ Openness.fFOrEquivOn_fibreTransform_iff_of_point_eq f₁ f₂ hS' hf₁ hfl₁
    hf₂ hfl₂ K hK hK' h₁ h₂ equiv x y hxy
  ⟨h false, h true⟩

/-- **Theorem 12.3**, by `DCAG.Openness.isOpen_FMLocus_and_isOpen_fmLocus`. -/
theorem thm_openness_for_equivalence_fullfaithful_dbcoh (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    IsOpen (FMLocus f₁ f₂ K) ∧ IsOpen (fmLocus f₁ f₂ K) :=
  Openness.isOpen_FMLocus_and_isOpen_fmLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK hK' h₁ h₂

/-- **Corollary 12.4**, by
`DCAG.Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq`. -/
theorem cor_deform {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    ptsMap t ⁻¹' fmLocus f₁ f₂ K =
        fmLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K) ∧
      ptsMap t ⁻¹' FMLocus f₁ f₂ K =
        FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  Openness.preimage_fmLocus_eq_and_preimage_FMLocus_eq f₁ f₂ t hS' hf₁ hfl₁ hf₂ hfl₂ K hK hK'
    h₁ h₂

/-- **Corollary 12.5** (1), by
`DCAG.Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent` and
`DCAG.Openness.areFourierMukaiPartners_baseChange`. -/
theorem cor_FM_partners_detects_surjectivity1 {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) :
    (∀ K : D B S hS (Limits.pullback f₁ f₂), Dqc _ K → DCAG.AlgebraicSpace.IsPseudoCoherent
      _ K →
      IsRelPerfOverFst f₁ f₂ K → IsRelPerfOverSnd f₁ f₂ K →
        (FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
          FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t
            K)) ∧
        (IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
          IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t
            K))) ∧
      (Openness.AreFourierMukaiPartners f₁ f₂ →
        Openness.AreFourierMukaiPartners (pullback.snd f₁ t) (pullback.snd f₂ t)) :=
  ⟨fun _ hK hK' h₁ h₂ ↦
    have h := Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent f₁ f₂ t hS' hT hf₁
      hfl₁ hf₂ hfl₂ hK hK' h₁ h₂
    ⟨(h false).1, (h true).1⟩,
    Openness.areFourierMukaiPartners_baseChange f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂⟩

/-- **Corollary 12.5** (2), by
`DCAG.Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent`. -/
theorem cor_FM_partners_detects_surjectivity2 {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : IsSurjective B S hS t.hom)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) ∧
      (IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K)
        →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) :=
  have h := Openness.fFOrEquivOn_dbCoh_baseChange_and_surjective_descent f₁ f₂ t hS' hT hf₁ hfl₁
    hf₂ hfl₂ hK hK' h₁ h₂
  ⟨(h false).2 ht, (h true).2 ht⟩

/-- **Lemma 12.7**, by `DCAG.Openness.isTorIndependentSquare_representativeCube`. -/
theorem lem_residue_cube_tor_independent (hfl₁ : IsFlatHom f₁) (hfl₂ : IsFlatHom f₂)
    (x : Representative S') : BaseChange.CubeFacesTorIndependent f₁ f₂ x.hom :=
  Openness.isTorIndependentSquare_representativeCube f₁ f₂ hfl₁ hfl₂ x

/-- **Proposition 12.8**, by
`DCAG.Openness.isOpen_relPerfLocusFst` and
`DCAG.Openness.isOpen_relPerfLocusSnd`. -/
theorem prop_relatively_perfect_locus (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    (IsFlatHom f₂ →
      IsOpen {p : Pts S' | ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)} ∧
        {p : Pts S' | ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)} =
        {p : Pts S' | ∀ x : Representative S', x.Represents p →
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)}) ∧
    (IsFlatHom f₁ →
      IsOpen {p : Pts S' | ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)} ∧
        {p : Pts S' | ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)} =
        {p : Pts S' | ∀ x : Representative S', x.Represents p →
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)}) :=
  ⟨fun hfl₂ ↦ ⟨Openness.isOpen_relPerfLocusFst f₁ f₂ hS' hf₁ hf₂ hfl₂ hK,
      Openness.relPerfLocusFst_eq_forall f₁ f₂ hS' hf₁ hf₂ hfl₂ hK⟩,
    fun hfl₁ ↦ ⟨Openness.isOpen_relPerfLocusSnd f₁ f₂ hS' hf₁ hfl₁ hf₂ hK,
      Openness.relPerfLocusSnd_eq_forall f₁ f₂ hS' hf₁ hfl₁ hf₂ hK⟩⟩

/-- **Theorem 12.9** (1), by `DCAG.Openness.isOpen_FMLocus_and_preimage_FMLocus_eq`. -/
theorem thm_fm_locus_weak_approx1 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (E : D B S hS (Limits.pullback f₁ f₂)) (hE : DbCoh _ E) :
    IsOpen (FMLocus f₁ f₂ E) :=
  (Openness.isOpen_FMLocus_and_preimage_FMLocus_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE).1

/-- **Theorem 12.9** (2), by `DCAG.Openness.isOpen_FMLocus_and_preimage_FMLocus_eq`. -/
theorem thm_fm_locus_weak_approx2 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (E : D B S hS (Limits.pullback f₁ f₂)) (hE : DbCoh _ E)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ S') :
    ptsMap t ⁻¹' FMLocus f₁ f₂ E =
      FMLocus (pullback.snd f₁ t) (pullback.snd f₂ t)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t E) :=
  (Openness.isOpen_FMLocus_and_preimage_FMLocus_eq f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE).2 T t

end Loci

open scoped Topology in
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Example 12.10**, by
`DCAG.Openness.not_isOpen_FMLocus_primeSkyscraperKernel`. -/
theorem ex_fm_locus_counterexample (p : ℕ+ → ℕ)
    [∀ n, Fact (p n).Prime] (hp : StrictMono p)
    (h𝔽 : ∀ n, B.Contains (Spec (.of (ULift.{u} (ZMod (p n))))))
    (t : ∀ n, AlgebraicSpace.fieldSpace B.contains_terminal (h𝔽 n) (terminal.from _) ⟶
      AlgebraicGeometry.yonedaSpace B (⊤_ Scheme.{u}) B.contains_terminal
        (Over.mk (𝟙 (B.obj B.contains_terminal))))
    (P : Cofan fun n : ℕ+ ↦ ((push (t n)).obj (IntegralTransform.structureObj _))⟦(n : ℤ)⟧)
    (hP : IsColimit P) :
    letI Z := AlgebraicGeometry.yonedaSpace B (⊤_ Scheme.{u}) B.contains_terminal
      (Over.mk (𝟙 (B.obj B.contains_terminal)))
    letI K : D B _ B.contains_terminal Z := IntegralTransform.structureObj _ ⊞ P.pt
    letI K' : D B _ B.contains_terminal (Limits.pullback (𝟙 Z) (𝟙 Z)) :=
      (pull (pullback.fst _ _)).obj K
    letI U : Set (Pts Z) := (Set.range fun n ↦ (AlgebraicSpace.ofHom (t n)).point)ᶜ
    DminusCoh _ K ∧
      Nonempty ((transformOver (𝟙 Z) (𝟙 Z) K').obj (IntegralTransform.structureObj Z) ≅ K) ∧
      (¬ ∃ a : ℤ, K.IsGE a) ∧
      (¬ ∀ E, DbCoh Z E → DbCoh Z ((transformOver (𝟙 Z) (𝟙 Z) K').obj E)) ∧
      (∀ x : Representative Z,
        ((∀ n, ¬ x.Represents (AlgebraicSpace.ofHom (t n)).point) →
          Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space) ∧
            Nonempty (DCAG.IntegralTransform.fibreTransform (𝟙 Z) (𝟙 Z) x.hom K' ≅ 𝟭 _)) ∧
        (∀ n, x.Represents (AlgebraicSpace.ofHom (t n)).point →
          Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space ⊞
            ((IntegralTransform.structureObj x.space)⟦(n : ℤ)⟧ ⊞
              (IntegralTransform.structureObj x.space)⟦(n + 1 : ℤ)⟧)) ∧
            Nonempty (DCAG.IntegralTransform.fibreTransform (𝟙 Z) (𝟙 Z) x.hom K' ≅
              𝟭 _ ⊞ (shiftFunctor _ (n : ℤ) ⊞ shiftFunctor _ (n + 1 : ℤ))) ∧
            ¬ FullyFaithfulOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform (𝟙 Z)
              (𝟙 Z) x.hom K') ∧
            ¬ FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform
              (𝟙 Z) (𝟙 Z) x.hom K'))) ∧
      FMLocus (𝟙 Z) (𝟙 Z) K' = U ∧ fmLocus (𝟙 Z) (𝟙 Z) K' = U ∧
        ¬ IsOpen[instTopologicalSpacePts Z] U := by
  have hlt (a : ℤ) : ∃ n : ℕ+, -(n : ℤ) < a :=
    ⟨⟨(-a).toNat + 1, Nat.succ_pos _⟩, by
      have h := Int.self_le_toNat (-a)
      rw [PNat.mk_coe, Nat.cast_add_one]
      exact neg_lt.1 (h.trans_lt (lt_add_one _))⟩
  have ht : t = fun n ↦ BaseChange.primeFieldHom B (p n) := by
    ext n U x
    exact Over.mkIdTerminal.hom_ext _ _
  subst ht
  let e : IntegralTransform.structureObj _ ⊞ P.pt ≅ BaseChange.primeSkyscraperSum B p :=
    biprod.mapIso (Iso.refl _) (hP.coconePointUniqueUpToIso (colimit.isColimit _))
  let e' :=
    (pull (pullback.fst (𝟙 (BaseChange.specIntSpace B)) (𝟙 (BaseChange.specIntSpace B)))).mapIso e
  obtain ⟨h₁, ⟨⟨h₂⟩, h₃, h₄⟩, -, h₆, h₇, h₈⟩ :=
    Openness.not_isOpen_FMLocus_primeSkyscraperKernel B hp
  let i := transformOverMapIso (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) e'
  refine ⟨Invariance.dminusCoh_of_iso e.symm h₁, ⟨i.app _ ≪≫ h₂ ≪≫ e.symm⟩, ?_,
    fun h ↦ h₄ fun E hE ↦ (DbCoh _).prop_of_iso (i.app E) (h E hE),
    fun x ↦ fibres_of_iso_primeSkyscraperSum B p x hp.injective e, ?_, ?_, h₈⟩
  · rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := hlt a
    have ha' : (BaseChange.primeSkyscraperSum B p).IsGE a :=
      DerivedCategory.TStructure.t.isGE_of_iso e a
    exact h₃ n ((DerivedCategory.isGE_iff _ _).1 ha' _ hn)
  · exact (Openness.FMLocus_eq_of_iso _ _ e').trans h₆
  · exact (Openness.fmLocus_eq_of_iso _ _ e').trans h₇

end GL26
