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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.Flat
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.QuasiAffine
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.CoheratorIndependence
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.InternalHomPullbackCounterexample
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.PullbackFiniteTorDimension
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.PushforwardTrace
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.TensorHomNatural
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.DerivedFibreSupport
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiAffineFromQuasiAffine
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Composition
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.InducedEquivalence
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.PartnersEquivalence
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FiniteTorDimensionComparison
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineFinitePresentationFibreProduct

/-!
# Supports, internal Homs and kernels: the solution of the comparator for [GL26]

The statements of `preprints/Full/GL26.lean` on the preliminaries on supports, internal Homs and
kernels (Section 2), proved from the library's tagged theorems.  This is a part of the solution
module `Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.IntegralTransform DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Remark 2.6**, by `DCAG.Invariance.isEquivalenceOn_tfae`. -/
theorem rmk_equivalences_induced {Y₁ Y₂ : AlgebraicSpaces B S hS} (hY₁ : IsNoetherianSpace Y₁)
    (hY₂ : IsNoetherianSpace Y₂)
    (Φ : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory) [Φ.CommShift ℤ] [Φ.IsTriangulated]
    (hΦ : ∀ I : Type u, PreservesColimitsOfShape (Discrete I) Φ) :
    List.TFAE
      [Φ.IsEquivalence,
        IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ DminusCoh Y₁ A.obj)
          (fun A : (Dqc Y₂).FullSubcategory ↦ DminusCoh Y₂ A.obj) Φ,
        IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ DbCoh Y₁ A.obj)
          (fun A : (Dqc Y₂).FullSubcategory ↦ DbCoh Y₂ A.obj) Φ,
        IsEquivalenceOn (fun A : (Dqc Y₁).FullSubcategory ↦ Perf Y₁ A.obj)
          (fun A : (Dqc Y₂).FullSubcategory ↦ Perf Y₂ A.obj) Φ] :=
  Invariance.isEquivalenceOn_tfae hY₁ hY₂ Φ hΦ

/-- **Remark 2.7**, by `DCAG.Invariance.isRelPerfOver_of_isEquivalenceOn`. -/
theorem rem_rel_perfect_is_free {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DminusCoh _ K)
    (h : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (DminusCoh Y₁) (DminusCoh Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K) ∨
      IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)) :
    IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K ∧ DbCoh _ K := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hP := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂
    (BaseChange.isProperHom_snd hf₁)
  have h' := Invariance.isRelPerfOver_of_isEquivalenceOn f₁ f₂ hS' hY₁ hY₂ hf₁ hf₂ K hK h
  exact ⟨h'.1, h'.2, RelativelyPerfect.dbqc_of_isRelativelyPerfect _ h'.1,
    BaseChange.isPseudoCoherent_of_dminusCoh hP hK⟩

/-- **Lemma 2.9**, by `DCAG.AlgebraicSpace.supp_eq_derivedFibreSupport`. -/
theorem lem_support_is_cohomological_for_finite_type_cohomology {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) (E : D B S hS X) (hE : Dqc X E)
    (hcoh : ∀ j : ℤ,
      coh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E)) :
    supp X E = {p | ∃ i : Representative X, i.Represents p ∧ ¬ IsZero ((pull i.hom).obj E)} ∧
      ∀ i j : Representative X, i.point = j.point →
        (IsZero ((pull i.hom).obj E) ↔ IsZero ((pull j.hom).obj E)) :=
  ⟨DCAG.AlgebraicSpace.supp_eq_derivedFibreSupport X hX E hE hcoh,
    fun _ _ hij ↦ AlgebraicSpace.isZero_pull_iff_of_point_eq E hE hij⟩

/-- **Lemma 2.10**, by `DCAG.AlgebraicSpace.tensorSheafHomIso`. -/
theorem lem_rhom_tensor_morphism (X : AlgebraicSpaces B S hS) :
    ∃ e : ∀ K M L : D B S hS X, Perf X K →
        (tensorObj K (sheafHomObj M L) ≅ sheafHomObj (sheafHomObj K M) L),
      (∀ (K M : D B S hS X) (hK : Perf X K) {L L' : D B S hS X} (l : L ⟶ L'),
        ((tensor X).obj K).map (((DCAG.AlgebraicSpace.sheafHom X).obj (op M)).map l) ≫
          (e K M L' hK).hom =
          (e K M L hK).hom ≫
            ((DCAG.AlgebraicSpace.sheafHom X).obj (op (sheafHomObj K M))).map l) ∧
      (∀ (K L : D B S hS X) (hK : Perf X K) {M' M : D B S hS X} (m : M' ⟶ M),
        ((tensor X).obj K).map (((DCAG.AlgebraicSpace.sheafHom X).map m.op).app L) ≫
          (e K M' L hK).hom =
          (e K M L hK).hom ≫
            ((DCAG.AlgebraicSpace.sheafHom X).map
              (((DCAG.AlgebraicSpace.sheafHom X).obj (op K)).map m).op).app L) ∧
      ∀ (M L : D B S hS X) {K K' : D B S hS X} (hK : Perf X K) (hK' : Perf X K') (k : K ⟶ K'),
        ((tensor X).map k).app (sheafHomObj M L) ≫ (e K' M L hK').hom =
          (e K M L hK).hom ≫
            ((DCAG.AlgebraicSpace.sheafHom X).map
              (((DCAG.AlgebraicSpace.sheafHom X).map k.op).app M).op).app L :=
  ⟨fun K M L hK ↦ tensorSheafHomIsoApp K M L hK,
    fun K M hK _ _ l ↦ tensorSheafHomIsoApp_naturality K M hK l,
    fun K L hK _ _ m ↦ tensorSheafHomIsoApp_naturality_M K hK m L,
    fun M L _ _ hK hK' k ↦ tensorSheafHomIsoApp_naturality_K hK hK' k M L⟩

section InternalHom

variable {X : AlgebraicSpaces B S hS} {Q : D B S hS X ⥤ (Dqc X).FullSubcategory}

/-- **Lemma 2.11**, by `DCAG.AlgebraicSpace.qcHomIso`. -/
theorem lem_internal_hom (adj : (Dqc X).ι ⊣ Q) (E : (Dqc X).FullSubcategory)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R) :
    Nonempty (R ≅ (Dqc X).ι ⋙ (DCAG.AlgebraicSpace.sheafHom X).obj (op E.obj) ⋙ Q) ∧
      (∀ L : (Dqc X).FullSubcategory, Dqc X (sheafHomObj E.obj L.obj) →
        IsIso (adj.counit.app (sheafHomObj E.obj L.obj))) ∧
      ∀ L : (Dqc X).FullSubcategory, DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj →
        DplusQc X L.obj →
        Dqc X (sheafHomObj E.obj L.obj) :=
  ⟨⟨AlgebraicSpace.qcHomIso adj E adjR⟩,
    fun _ hL ↦ adj.isIso_counit_app_of_iso (Y := ⟨_, hL⟩) (Iso.refl _),
    fun _ hE hL ↦ sheafHomObj_mem_Dqc_of_isPseudoCoherent hE hL⟩

/-- **Lemma 2.11**, by `DCAG.AlgebraicSpace.coheratorAdj`. -/
theorem lem_internal_hom_isLeftAdjoint (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) : (Dqc X).ι.IsLeftAdjoint :=
  (coheratorAdj X hXqc hXqs).isLeftAdjoint

end InternalHom

/-- **Remark 2.12**, by `DCAG.AlgebraicSpace.isIso_pushforwardQcHomTrace`. -/
theorem remark_2_12 {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqs : IsQuasiSeparatedSpace Y)
    {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
    {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
    (L : (Dqc X).FullSubcategory) (K : (Dqc Y).FullSubcategory) :
    IsIso (pushforwardQcHomTrace f hXqc hXqs hYqs adjX adjY L K) :=
  isIso_pushforwardQcHomTrace f hXqc hXqs hYqs adjX adjY L K

/-- **Remark 2.12**, the first map, by
`DCAG.AlgebraicSpace.not_isIso_smallEtalePushforwardTrace_affineLineMap`. -/
theorem remark_2_12_first_map :
    ∃ (hXqc : IsQuasiCompactSpace B _ B.contains_terminal
      (affineLineAlgebraicSpace B _ B.contains_terminal).1)
      (hXqs : IsQuasiSeparatedSpace (affineLineAlgebraicSpace B _ B.contains_terminal))
      (hYqs : IsQuasiSeparatedSpace (affineBaseSpace B _ B.contains_terminal))
      (hL : Dqc (affineLineAlgebraicSpace B _ B.contains_terminal)
        (IntegralTransform.structureObj _))
      (hK : Dqc (affineBaseSpace B _ B.contains_terminal) (IntegralTransform.structureObj _)),
      ¬ IsIso (smallEtalePushforwardTrace B.contains_terminal
        (affineLineMap B _ B.contains_terminal) hXqc hXqs hYqs
        ⟨_, hL⟩ ⟨_, hK⟩) :=
  DCAG.AlgebraicSpace.not_isIso_smallEtalePushforwardTrace_affineLineMap

/-- **Lemma 2.14**, by
`DCAG.AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective`. -/
theorem lem_faithfully_flat_is_conservative {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) : (pullQc f).ReflectsIsomorphisms := by
  refine ⟨fun {E F} φ hφ ↦ ?_⟩
  have h : IsIso ((pull f).map φ.hom) := inferInstanceAs (IsIso ((Dqc Y).ι.map ((pullQc f).map φ)))
  have h' : IsIso ((Dqc X).ι.map φ) :=
    AlgebraicSpace.isIso_of_isIso_pull_map_of_isFlat_of_isSurjective f hf hs φ.hom E.property
      F.property h
  exact isIso_of_reflects_iso φ (Dqc X).ι

/-- **Lemma 2.15**, by `DCAG.AlgebraicSpace.tfae_isZero_pull`. -/
theorem lem_zero_object_via_covers {X : AlgebraicSpaces B S hS} (E : D B S hS X) (hE : Dqc X E) :
    List.TFAE
      [IsZero E,
        ∀ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X), IsFlatHom f → IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          IsSmoothHom f ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E),
        ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ X),
          IsFlatHom f ∧ IsSurjective B S hS f.hom ∧ IsZero ((pull f).obj E)] :=
  AlgebraicSpace.tfae_isZero_pull E hE

/-- **Lemma 2.15**, by `isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective` of
`DCAG.AlgebraicSpace`. -/
theorem lem_zero_object_via_covers_homology {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsFlatHom f) (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (j : ℤ)
    (hE : qcoh X ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E))
    (h : IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
      ((pull f).obj E))) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) j).obj E) :=
  AlgebraicSpace.isZero_homology_of_isZero_homology_pull_of_isFlat_of_isSurjective f hf hs E j hE h

section PullbackOfInternalHom

variable {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hXqc : IsQuasiCompactSpace B S hS X.1)
  (hXqs : IsQuasiSeparatedSpace X) (hYqc : IsQuasiCompactSpace B S hS Y.1)
  (hYqs : IsQuasiSeparatedSpace Y)
  {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
  {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
  (E G : (Dqc X).FullSubcategory)

include hXqc hXqs hYqc hYqs

-- The statement carries the printed quasi-compactness and quasi-separatedness hypotheses, which
-- the proof does not use.
set_option linter.unusedSectionVars false in
/-- **Lemma 2.16**, by `DCAG.AlgebraicSpace.isIso_qcHomPullbackMap_of_perf`. -/
theorem lem_gortz_wedhorn_internal_hom1 (hE : Perf X E.obj) :
    IsIso (qcHomPullbackMap f adjX adjY E G) :=
  isIso_qcHomPullbackMap_of_perf f adjX adjY E G hE

/-- **Lemma 2.16**, by
`DCAG.AlgebraicSpace.isIso_qcHomPullbackMap_of_isPseudoCoherent`. -/
theorem lem_gortz_wedhorn_internal_hom2 (hf : HasGlobalFiniteTorDimension f)
    (hE : DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj) (hG : DplusQc X G.obj) :
    IsIso (qcHomPullbackMap f adjX adjY E G) :=
  AlgebraicSpace.isIso_qcHomPullbackMap_of_isPseudoCoherent f
    (hf.hasFiniteTorDimension hXqc hXqs hYqc hYqs) hXqc hXqs hYqc adjX adjY E G hE hG

end PullbackOfInternalHom

open scoped ZeroObject in
/-- **Example 2.17**, by `DCAG.AlgebraicSpace.not_isIso_qcHomPullbackMap_dualNumber` and the
six theorems before it. -/
theorem example_2_17 {k : Type u} [Field k] (hA : B.Contains (Spec (.of (DualNumber k))))
    (hk : B.Contains (Spec (.of k)))
    (i : AlgebraicSpace.fieldSpace hA hk
        (Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)) ⟶
      AlgebraicGeometry.yonedaSpace B _ hA (Over.mk (𝟙 (B.obj hA)))) :
    letI U : BigFppfOver B _ hA := Over.mk (𝟙 (B.obj hA))
    haveI : IsAffine ((BigFppfOver.toScheme B _ hA).obj U) :=
      inferInstanceAs (IsAffine (Spec (.of (DualNumber k))))
    letI X : AlgebraicSpaces B _ hA := AlgebraicGeometry.yonedaSpace B _ hA U
    letI ε : Γ((BigFppfOver.toScheme B _ hA).obj U, ⊤) :=
      (Scheme.ΓSpecIso (.of (DualNumber k))).inv DualNumber.eps
    letI E : D B _ hA X := (representedAffineDerivedAssociated B _ hA U).obj
      ((DerivedCategory.singleFunctor _ 0).obj (ModuleCat.of _ (_ ⧸ Ideal.span {ε})))
    IsFlatHom (𝟙 X) ∧ IsFinitePresentation B _ hA (𝟙 X : X ⟶ X).hom ∧
      DCAG.AlgebraicSpace.IsPseudoCoherent X E ∧
      DCAG.RelativelyPerfect.IsRelativelyPerfect (𝟙 X) (IntegralTransform.structureObj X) ∧
      Nonempty (sheafHomObj E (IntegralTransform.structureObj X) ≅ E) ∧
      Nonempty ((pull i).obj E ≅ DerivedCategory.Q.obj
        (CochainComplex.zeroDifferentialComplex fun n : ℤ ↦
          if n ≤ 0 then SheafOfModules.unit _ else 0)) ∧
      Nonempty ((pull i).obj (IntegralTransform.structureObj X) ≅
        IntegralTransform.structureObj _) ∧
      (∀ j : ℕ, Nonempty ((DerivedCategory.homologyFunctor _ (-(j : ℤ))).obj
        ((pull i).obj (sheafHomObj E (IntegralTransform.structureObj X))) ≅
          SheafOfModules.unit _)) ∧
      Nonempty (sheafHomObj ((pull i).obj E) ((pull i).obj (IntegralTransform.structureObj X)) ≅
        DerivedCategory.Q.obj (CochainComplex.zeroDifferentialComplex fun n : ℤ ↦
          if 0 ≤ n then SheafOfModules.unit _ else 0)) ∧
      IsZero ((DerivedCategory.homologyFunctor _ (-1)).obj
        (sheafHomObj ((pull i).obj E) ((pull i).obj (IntegralTransform.structureObj X)))) ∧
      ∀ (hE : Dqc X E) (hF : Dqc X (IntegralTransform.structureObj X))
        {QX : D B _ hA X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)
        {QY : D B _ hA _ ⥤ (Dqc _).FullSubcategory} (adjY : (Dqc _).ι ⊣ QY),
        ¬ IsIso (qcHomPullbackMap i adjX adjY ⟨E, hE⟩ ⟨_, hF⟩) := by
  have hi : i = DCAG.AlgebraicSpace.dualNumberClosedPoint k hA hk := by
    ext U x
    exact Over.mkIdTerminal.hom_ext _ _
  subst hi
  exact ⟨isFlat_id _ _ _ (isAlgebraicSpace_yoneda _ _ _ _),
    isFinitePresentation_id _ _ _ (isAlgebraicSpace_yoneda _ _ _ _),
    isPseudoCoherent_dualNumberResidue k hA, isRelativelyPerfect_id_structureDerived _,
    nonempty_sheafHom_dualNumberResidue_iso k hA,
    nonempty_pull_dualNumberResidue_iso k hA hk,
    nonempty_pull_structureDerived_dualNumber_iso k hA hk,
    nonempty_homology_pull_sheafHom_dualNumberResidue_iso k hA hk,
    nonempty_sheafHom_pull_dualNumberResidue_iso k hA hk,
    isZero_homology_sheafHom_pull_dualNumberResidue k hA hk (by lia),
    fun _ _ _ adjX _ adjY ↦ not_isIso_qcHomPullbackMap_dualNumber k hA hk adjX adjY⟩

/-- **Lemma 2.18**, by `DCAG.AlgebraicSpace.isQuasiAffineHom_of_comp_of_diagonal`. -/
theorem lem_quasi_affine_via_diagonal {X Y Z : AlgebraicSpaces B S hS} (g : Z ⟶ Y) (h : Z ⟶ X)
    (f : Y ⟶ X) (w : g ≫ f = h) (hh : AlgebraicSpace.IsQuasiAffineHom h)
    (hΔ : AlgebraicSpace.IsQuasiAffineHom (pullback.diagonal f)) : AlgebraicSpace.IsQuasiAffineHom
      g :=
  AlgebraicSpace.isQuasiAffineHom_of_comp_of_diagonal g h f w hh hΔ

/-- **Lemma 2.19**, by `DCAG.AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine`. -/
theorem lem_quasi_affine_diagonal {X : AlgebraicSpaces B S hS}
    (hX : IsQuasiSeparatedSpace X) (U : BigFppfOver B S hS)
    (hU : Scheme.IsQuasiAffine ((BigFppfOver.toScheme B S hS).obj U))
    (f : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X) : AlgebraicSpace.IsQuasiAffineHom f :=
  AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hX U hU f

/-- **Lemma 2.25**, by `DCAG.IntegralTransform.nonempty_transformOver_diagKernel_iso`. -/
theorem lem_funct_on_kernel {S' Y : AlgebraicSpaces B S hS} (f : Y ⟶ S') (hf : IsProperHom f) :
    Nonempty ((Dqc Y).ι ⋙ transformOver f f (IntegralTransform.diagKernel f) ≅ (Dqc Y).ι) :=
  IntegralTransform.nonempty_transformOver_diagKernel_iso f hf

/-- **Lemma 2.26**, by `DCAG.IntegralTransform.nonempty_transformOver_comp_iso_convolution`.
-/
theorem lem_convolution {S' Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (f₃ : Y₃ ⟶ S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂)
    (K₁ : D B S hS (Limits.pullback f₁ f₂)) (hK₁ : Dqc _ K₁)
    (K₂ : D B S hS (Limits.pullback f₂ f₃)) (hK₂ : Dqc _ K₂) :
    Nonempty ((Dqc Y₁).ι ⋙ transformOver f₁ f₂ K₁ ⋙ transformOver f₂ f₃ K₂ ≅
      (Dqc Y₁).ι ⋙ transformOver f₁ f₃ (IntegralTransform.convolution f₁ f₂ f₃ K₁ K₂)) :=
  IntegralTransform.nonempty_transformOver_comp_iso_convolution hf₁ hfl₁ hf₂ hK₁ hK₂

/-- **Remark 2.27**, by `DCAG.Openness.equivalence_areFourierMukaiPartners`. -/
theorem rem_FMP_is_equivalence_relation {S' : AlgebraicSpaces B S hS}
    (hS' : IsNoetherianSpace S') :
    Equivalence fun p q : {p : Σ Y : AlgebraicSpaces B S hS, Y ⟶ S' //
      IsProperHom p.2 ∧ IsFlatHom p.2} ↦ Openness.AreFourierMukaiPartners p.1.2 q.1.2 :=
  Openness.equivalence_areFourierMukaiPartners hS'

end GL26
