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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Supported.PullbackPushforward
import TopicsForDerivedCategoriesInGeometry.Duality.ProperShriek
import TopicsForDerivedCategoriesInGeometry.Duality.Recollement
import TriangulatedCategories.PreferredEquivalence.CompactTStructure
import TriangulatedCategories.PreferredEquivalence.Gluing
import DerivedCategoriesInGeometry.AlgebraicSpace.PreferredEquivalence.Qcqs
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.NonVacuity
import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.PerfVanishing
import TriangulatedCategories.WeakApproximability.GluedTStructure

/-!
# The solution of the third-tier comparator for [GL26]: Appendix A

The statements of `preprints/Full/GL26.lean` on preferred equivalence classes, proved from the
library's tagged theorems.
-/

namespace GL26

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.Duality
open DCAG.WeakApproximability (Recollement IsZeroDetecting)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Appendix A: preferred equivalence classes -/

section Gluing

open CategoryTheory.Triangulated DCAG.WeakApproximability

universe w vZ uZ vD uD vU uU

/-- **Lemma A.1**, by `DCAG.PreferredEquivalence.glued_tStructure_of_recollement`. -/
theorem lem_BNP_weak_version_for_glueing {DZ : Type uZ} {D : Type uD} {DU : Type uU}
    [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU] [Preadditive DZ] [Preadditive D]
    [Preadditive DU] [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU] [HasShift DZ ℤ]
    [HasShift D ℤ] [HasShift DU ℤ] [∀ n : ℤ, (shiftFunctor DZ n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [∀ n : ℤ, (shiftFunctor DU n).Additive]
    [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
    [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
    [CategoryTheory.IsTriangulated DU] [LocallySmall.{w} D] [HasCoproducts.{w} D]
    (R : Recollement DZ D DU) (GU : DU) (hGU : IsCompactAb.{w} GU) (G' : D)
    (hG' : IsCompactAb.{w} G') (hG'g : IsZeroDetecting G') (tU : TStructure DU)
    (htU : tU.le 0 = Coprod.{w} (shiftTail GU 0)) (m : ℤ)
    (hm : tU.le m (R.jStar.obj G')) :
    IsCompactAb.{w} (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧
      IsZeroDetecting (G'⟦m⟧ ⊞ R.jShriek.obj GU) ∧
      ∃ (tZ : TStructure DZ) (t : TStructure D),
        tZ.le 0 = Coprod.{w}
          (shiftTail (R.iStar.obj (G'⟦m⟧ ⊞ R.jShriek.obj GU)) 0) ∧
        t.le 0 = Coprod.{w} (shiftTail (G'⟦m⟧ ⊞ R.jShriek.obj GU) 0) ∧
        (∀ (n : ℤ) (E : D),
          (t.le n E ↔ tZ.le n (R.iStar.obj E) ∧ tU.le n (R.jStar.obj E)) ∧
            (t.ge n E ↔ tZ.ge n (R.iShriek.obj E) ∧ tU.ge n (R.jStar.obj E))) ∧
        InPreferredClass.{w} t := by
  obtain ⟨hG, hGg, hiG, -, h⟩ :=
    DCAG.PreferredEquivalence.glued_tStructure_of_recollement R GU hGU G' hG' hG'g tU htU m
      hm
  have : LocallySmall.{w} DZ := locallySmall_of_faithful R.iLower
  let : Reflective R.iLower := { L := R.iStar, adj := R.iStarAdj }
  have : HasCoproducts.{w} DZ := fun J ↦ hasColimitsOfShape_of_reflective R.iLower
  obtain ⟨tZ, htZ⟩ := DCAG.PreferredEquivalence.exists_tStructure_le_zero_eq_coprod.{w} _
    hiG
  exact ⟨hG, hGg, tZ, R.gluedTStructure tZ tU, htZ, (h tZ htZ).1.symm,
    fun n E ↦ ⟨Iff.rfl, Iff.rfl⟩, (h tZ htZ).2 _ rfl⟩

end Gluing

/-- **Lemma A.2**, by `DCAG.AlgebraicSpace.pull_mem_dqc_supportedOn_preimage`. -/
theorem lem_support_for_pullback {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (Z : Set (Pts X))
    (hZc : IsClosed Z) (E : D B S hS X) (hE : DqcSupported X Z E) :
    DqcSupported Y (ptsMap f ⁻¹' Z) ((pull f).obj E) :=
  AlgebraicSpace.pull_mem_dqc_supportedOn_preimage f Z hZc E hE.1 hE.2

/-- **Lemma A.3**, by `DCAG.AlgebraicSpace.push_mem_dqc_supportedOn`. -/
theorem lem_support_for_pushforward {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) (Z : Set (Pts X))
    (hZc : IsClosed Z) (E : D B S hS Y) (hE : DqcSupported Y (ptsMap f ⁻¹' Z) E) :
    DqcSupported X Z ((push f).obj E) :=
  AlgebraicSpace.push_mem_dqc_supportedOn f hfqc hfqs Z hZc E hE.1 hE.2

section Supported

-- AxiomMath has several proofs of these properties; one is chosen here, so that the statements are
-- the same terms in the challenge and in its solution, whatever they import
attribute [local instance 10000]
  AlgebraicGeometry.Space.derivedCategoryB_isQuasicoherentOnSite_isStableUnderShift
  AlgebraicGeometry.Space.quasicoherentDerivedProperty_isTriangulated

/-- **Lemma A.4**, by `DCAG.Duality.exists_recollement_dqc_of_isOpenImmersion`. -/
theorem lem_spacey_recollement {U X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom) (hjqc : IsQuasiCompact B S hS j.hom)
    (hjq : IsQcqsHom j) :
    (∃ R : Recollement (Space.QuasicoherentDerivedCategory.{u, u} B S hS U.1 U.2)
        (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap j))ᶜ).FullSubcategory,
      Nonempty (R.iLower ⋙ (Dqc X).ι ≅ (Dqc U).ι ⋙ push j) ∧
        Nonempty (R.iStar ⋙ (Dqc U).ι ≅ (Dqc X).ι ⋙ pull j) ∧
        Nonempty (R.iShriek ≅ upperTimes j hjq) ∧
        Nonempty (R.jShriek ⋙ (Dqc X).ι ≅
          (quasicoherentDerivedSupportedOn X _).ι ⋙ (Dqc X).ι)) ∧
      ∀ W : Set (Pts X), IsClosed W → _root_.IsCompact Wᶜ →
        ∃ R : Recollement (quasicoherentDerivedSupportedOn U (ptsMap j ⁻¹' W)).FullSubcategory
            (quasicoherentDerivedSupportedOn X W).FullSubcategory
            (quasicoherentDerivedSupportedOn X (W ∩ (Set.range (ptsMap j))ᶜ)).FullSubcategory,
          Nonempty (R.iLower ⋙ (quasicoherentDerivedSupportedOn X W).ι ⋙ (Dqc X).ι ≅
            (quasicoherentDerivedSupportedOn U _).ι ⋙ (Dqc U).ι ⋙ push j) ∧
          Nonempty (R.iStar ⋙ (quasicoherentDerivedSupportedOn U _).ι ⋙ (Dqc U).ι ≅
            (quasicoherentDerivedSupportedOn X W).ι ⋙ (Dqc X).ι ⋙ pull j) ∧
          Nonempty (R.jShriek ⋙ (quasicoherentDerivedSupportedOn X W).ι ⋙ (Dqc X).ι ≅
            (quasicoherentDerivedSupportedOn X _).ι ⋙ (Dqc X).ι) :=
  ⟨exists_recollement_dqc_of_isOpenImmersion hXqc hXqs j hj hjqc hjq, fun W hW hWc ↦
    WeakApproximability.exists_recollement_dqcZ_of_isOpenImmersion hXqc hXqs j hj hjqc W hW hWc⟩

/-- **Remark A.5**, by `DCAG.WeakApproximability.Recollement.isCompactObject_jShriek_obj`.
-/
theorem rmk_stacky_recollement_compacts_preserved_by_ishriek {U X : AlgebraicSpaces B S hS}
    (j : U ⟶ X) :
    (∀ R : Recollement (Space.QuasicoherentDerivedCategory.{u, u} B S hS U.1 U.2)
        (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap j))ᶜ).FullSubcategory,
      (∀ J : Type u, PreservesColimitsOfShape (Discrete J) R.jStar) ∧
        ∀ M, IsCompactObject.{u} M → IsCompactObject.{u} (R.jShriek.obj M)) ∧
      ∀ (W : Set (Pts X))
        (R : Recollement (quasicoherentDerivedSupportedOn U (ptsMap j ⁻¹' W)).FullSubcategory
          (quasicoherentDerivedSupportedOn X W).FullSubcategory
          (quasicoherentDerivedSupportedOn X (W ∩ (Set.range (ptsMap j))ᶜ)).FullSubcategory),
        (∀ J : Type u, PreservesColimitsOfShape (Discrete J) R.jStar) ∧
          ∀ M, IsCompactObject.{u} M → IsCompactObject.{u} (R.jShriek.obj M) :=
  ⟨fun R ↦ ⟨fun _ ↦ R.jStarAdj.leftAdjoint_preservesColimits.preservesColimitsOfShape,
      fun _ hM ↦ R.isCompactObject_jShriek_obj hM⟩,
    fun W R ↦ WeakApproximability.preservesColimitsOfShape_jStar_and_isCompactObject_jShriek_obj j W
      R⟩

/-- **Lemma A.6**, by
`DCAG.WeakApproximability.isIso_edsAdj_unit_counit_and_preserves_isLE_isGE`. -/
theorem lem_etale_nbhd_preferred_class_equivalences {X V : AlgebraicSpaces B S hS}
    {U : Subfunctor X.1} (f : V ⟶ X)
    (hsq : IsElementaryDistinguishedSquare B S hS X.2 U f.hom)
    (hXqs : IsQuasiSeparatedSpace X) (hVqc : IsQuasiCompactSpace B S hS V.1)
    (hVqs : IsQuasiSeparatedSpace V) (W : Set (Pts X)) (hW : IsClosed W)
    (hWU : W ⊆ (Set.range (pointsMap B S hS U.toFunctor U.ι))ᶜ) :
    (∀ E : D B S hS X, DqcSupported X W E →
        DqcSupported V (ptsMap f ⁻¹' W) ((pull f).obj E) ∧ IsIso ((pullPushAdj f).unit.app E) ∧
          (∀ n : ℤ, (E.IsLE n → ((pull f).obj E).IsLE n) ∧
            (E.IsGE n → ((pull f).obj E).IsGE n)) ∧
          (Dbqc X E → Dbqc V ((pull f).obj E))) ∧
      ∀ F : D B S hS V, DqcSupported V (ptsMap f ⁻¹' W) F →
        DqcSupported X W ((push f).obj F) ∧ IsIso ((pullPushAdj f).counit.app F) ∧
          (∀ n : ℤ, (F.IsLE n → ((push f).obj F).IsLE n) ∧
            (F.IsGE n → ((push f).obj F).IsGE n)) ∧
          (Dbqc V F → Dbqc X ((push f).obj F)) := by
  have hfqc := WeakApproximability.isQuasiCompact_edsEtaleMap hsq hXqs hVqc
  have hfqs := WeakApproximability.isQuasiSeparated_edsEtaleMap hsq hVqs
  obtain ⟨h₁, h₂, h₃, h₄⟩ := WeakApproximability.isIso_edsAdj_unit_counit_and_preserves_isLE_isGE
    hsq hXqs hVqc
    hVqs W hW hWU
  have hb {Y : AlgebraicSpaces B S hS} {E : D B S hS Y} : Dbqc Y E ↔
      ((∃ a : ℤ, E.IsGE a) ∧ ∃ b : ℤ, E.IsLE b) ∧ Dqc Y E := by
    simp only [DerivedCategory.isGE_iff, DerivedCategory.isLE_iff]; rfl
  refine ⟨fun E hE ↦ ?_, fun F hF ↦ ?_⟩
  · let E' : AlgebraicSpace.DqcZ X W := ⟨⟨E, hE.1⟩, hE.2⟩
    have hs := AlgebraicSpace.pull_mem_dqc_supportedOn_preimage f W hW E hE.1 hE.2
    have ht (n : ℤ) : (E.IsLE n → ((pull f).obj E).IsLE n) ∧
        (E.IsGE n → ((pull f).obj E).IsGE n) := by
      have h := h₃ E' n
      simp only [WeakApproximability.standardTStructure_isLE_iff,
        WeakApproximability.standardTStructure_isGE_iff] at h
      exact h
    refine ⟨hs, ?_, ht, fun h ↦ ?_⟩
    · have h := WeakApproximability.pullPushZAdj_unit_app f W hfqc hfqs hW E'
      exact h ▸ @Functor.map_isIso _ _ _ _ _ _ (AlgebraicSpace.ιZ X W) _
        (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ h₁ E')
    · obtain ⟨⟨⟨a, ha⟩, b, hb'⟩, -⟩ := hb.1 h
      exact hb.2 ⟨⟨⟨a, (ht a).2 ha⟩, b, (ht b).1 hb'⟩, hs.1⟩
  · let F' : AlgebraicSpace.DqcZ V (ptsMap f ⁻¹' W) := ⟨⟨F, hF.1⟩, hF.2⟩
    have hs := AlgebraicSpace.push_mem_dqc_supportedOn f hfqc hfqs W hW F hF.1 hF.2
    have ht (n : ℤ) : (F.IsLE n → ((push f).obj F).IsLE n) ∧
        (F.IsGE n → ((push f).obj F).IsGE n) := by
      have h := h₄ F' n
      have h₅ := WeakApproximability.standardTStructure_isLE_iff (edsEtale B S hS hsq)
        (WeakApproximability.edsW hsq W) F' n
      have h₆ := WeakApproximability.standardTStructure_isGE_iff (edsEtale B S hS hsq)
        (WeakApproximability.edsW hsq W) F' n
      exact ⟨fun hn ↦ (WeakApproximability.standardTStructure_isLE_iff _ _ _ _).1 (h.1 (h₅.2 hn)),
        fun hn ↦ (WeakApproximability.standardTStructure_isGE_iff _ _ _ _).1 (h.2 (h₆.2 hn))⟩
    refine ⟨hs, ?_, ht, fun h ↦ ?_⟩
    · have h := WeakApproximability.pullPushZAdj_counit_app f W hfqc hfqs hW F'
      exact h ▸ @Functor.map_isIso _ _ _ _ _ _ (AlgebraicSpace.ιZ V _) _
        (@NatIso.isIso_app_of_isIso _ _ _ _ _ _ _ h₂ F')
    · obtain ⟨⟨⟨a, ha⟩, b, hb'⟩, -⟩ := hb.1 h
      exact hb.2 ⟨⟨⟨a, (ht a).2 ha⟩, b, (ht b).1 hb'⟩, hs.1⟩

/-- **Lemma A.7**, by
`DCAG.AlgebraicSpace.isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom`. -/
theorem lem_pullback_compact_generator {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hf : DCAG.AlgebraicSpace.IsQuasiAffineHom f) (W : Set (Pts X)) (hW : IsClosed W)
    (hWc : _root_.IsCompact Wᶜ)
    (G : (quasicoherentDerivedSupportedOn X W).FullSubcategory) (hG : IsCompactObject.{u} G)
    (hG' : IsZeroDetecting G) :
    ∃ (h : Dqc Y ((pull f).obj G.obj.obj))
      (h' : quasicoherentDerivedSupportedOn Y (ptsMap f ⁻¹' W) ⟨_, h⟩),
      IsCompactObject.{u} (⟨_, h'⟩ : (quasicoherentDerivedSupportedOn Y _).FullSubcategory) ∧
        IsZeroDetecting (⟨_, h'⟩ : (quasicoherentDerivedSupportedOn Y _).FullSubcategory) :=
  ⟨_, _, AlgebraicSpace.isCompactObject_and_isZeroDetecting_pullZ_obj_of_isQuasiAffineHom hYqc
    hYqs
    hXqc hXqs f hf W hW hWc G hG hG'⟩

/-- **Lemma A.8**, by `DCAG.PreferredEquivalence.pec_of_isElementaryDistinguishedSquare`. -/
theorem lem_etale_nbhd_preferred_class {X Y : AlgebraicSpaces B S hS} {U : Subfunctor X.1}
    (f : Y ⟶ X) (hsq : IsElementaryDistinguishedSquare B S hS X.2 U f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hUqc : IsQuasiCompactSpace B S hS U.toFunctor)
    (hUqs : IsAbsolutelyQuasiSeparated B S hS B.contains_terminal U.toFunctor)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hU : ∀ (V : AlgebraicSpaces B S hS) (v : V ⟶ edsOpen B S hS hsq),
      IsOpenImmersion B S hS v.hom → IsQuasiCompact B S hS v.hom →
      ∃ t : Triangulated.TStructure (quasicoherentDerivedSupportedOn (edsOpen B S hS hsq)
          (Set.range (ptsMap v))ᶜ).FullSubcategory,
        (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧
          DCAG.WeakApproximability.InPreferredClass.{u} t)
    (hY : ∀ (V : AlgebraicSpaces B S hS) (v : V ⟶ Y), IsOpenImmersion B S hS v.hom →
      IsQuasiCompact B S hS v.hom →
      ∃ t : Triangulated.TStructure
          (quasicoherentDerivedSupportedOn Y (Set.range (ptsMap v))ᶜ).FullSubcategory,
        (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧
          DCAG.WeakApproximability.InPreferredClass.{u} t)
    (V : AlgebraicSpaces B S hS) (v : V ⟶ X) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) :
    ∃ t : Triangulated.TStructure
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap v))ᶜ).FullSubcategory,
      (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧
        DCAG.WeakApproximability.InPreferredClass.{u} t := by
  have hU' : PreferredEquivalence.PEC (edsOpen B S hS hsq) :=
    (PreferredEquivalence.pec_iff_exists_tStructure (X := edsOpen B S hS hsq) hUqc hUqs).2 hU
  have hY' : PreferredEquivalence.PEC Y :=
    (PreferredEquivalence.pec_iff_exists_tStructure hYqc hYqs).2 hY
  have hX' : PreferredEquivalence.PEC X :=
    PreferredEquivalence.pec_of_isElementaryDistinguishedSquare hsq hXqc hXqs hUqc hUqs hYqc hYqs
      hU' hY'
  exact (PreferredEquivalence.pec_iff_exists_tStructure hXqc hXqs).1 hX' V v hv hvqc

/-- **Lemma A.9**, by `DCAG.PreferredEquivalence.pec_of_qcqs`. -/
theorem lem_preferred_eq_class (X : AlgebraicSpaces B S hS)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (V : AlgebraicSpaces B S hS) (v : V ⟶ X) (hv : IsOpenImmersion B S hS v.hom)
    (hvqc : IsQuasiCompact B S hS v.hom) :
    ∃ t : Triangulated.TStructure
        (quasicoherentDerivedSupportedOn X (Set.range (ptsMap v))ᶜ).FullSubcategory,
      (∀ n E, t.le n E ↔ E.obj.obj.IsLE n) ∧
        DCAG.WeakApproximability.InPreferredClass.{u} t :=
  (PreferredEquivalence.pec_iff_exists_tStructure hXqc hXqs).1
    (PreferredEquivalence.pec_of_qcqs X hXqc hXqs)
    V v hv hvqc

end Supported

end

end GL26
