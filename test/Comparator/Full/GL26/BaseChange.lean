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
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.BaseChangePseudoCoherent
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.Converse
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NoetherianBaseChange
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.QuasiAffineBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.Reflecting
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.TorIndependent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.BoundedCoherent.TrivialFibre
import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.UnboundedCounterexample
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeGenerators
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.CubeMates
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.Coaisle
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.Converse
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.PerfectViaCoherent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.AdjointBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.TorIndependentOfFlat
import TopicsForDerivedCategoriesInGeometry.Perfectness.Locus.IsOpen
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.StacksComparison

/-!
# Properness and base change: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on properness and base change (Section 6), proved from
the library's tagged theorems.  This is a part of the solution module
`Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.Duality DCAG.IntegralTransform DCAG.RelativelyPerfect
open DCAG.WeakApproximability (IsZeroDetecting)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance 10000]
  AlgebraicGeometry.Space.derivedCategoryB_isQuasicoherentOnSite_isStableUnderShift in
/-- **Lemma 6.1**, by `DCAG.BaseChange.exists_isGE_iff_hom_shift_eq_zero` and
`DCAG.BaseChange.exists_isLE_iff_hom_shift_neg_eq_zero`. -/
theorem lem_boundedness_via_coaisle {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X) :
    (∀ Z : Set (Pts X), IsClosed Z → _root_.IsCompact Zᶜ →
      ∀ G E : (quasicoherentDerivedSupportedOn X Z).FullSubcategory,
        IsCompactObject.{u} G → IsZeroDetecting G →
        ((∃ a : ℤ, (E.obj.obj : D B S hS X).IsGE a) ↔
          ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ g : G⟦t⟧ ⟶ E, g = 0)) ∧
      ∀ G E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2, IsCompactGeneratorQc G →
        ((∃ b : ℤ, (qcObj E).IsLE b) ↔
          ∃ i : ℤ, 0 ≤ i ∧ ∀ t : ℤ, i ≤ t → ∀ g : (qcObj G)⟦-t⟧ ⟶ qcObj E, g = 0) := by
  refine ⟨fun Z hZc hZq G E hG hG' ↦ (exists_congr fun a ↦
    (WeakApproximability.standardTStructure_isGE_iff X Z E a).symm).trans
      (BaseChange.exists_isGE_iff_hom_shift_eq_zero X Z hXqc hXqs hZc hZq G hG hG' E),
    fun G E hG ↦ ?_⟩
  let ι := AlgebraicSpace.ιZ X Set.univ
  let G' : AlgebraicSpace.DqcZ X Set.univ := ⟨G, fun _ ↦ Set.subset_univ _⟩
  let E' : AlgebraicSpace.DqcZ X Set.univ := ⟨E, fun _ ↦ Set.subset_univ _⟩
  have hom (n : ℤ) (F : AlgebraicSpace.DqcZ X Set.univ) :
      (∀ g : G'⟦n⟧ ⟶ F, g = 0) ↔ ∀ g : (qcObj G)⟦n⟧ ⟶ qcObj F.obj, g = 0 := by
    refine ⟨fun h g ↦ ?_, fun h g ↦ ι.map_injective ?_⟩
    · have h₁ := congrArg ι.map (h ((AlgebraicSpace.fullyFaithfulιZ X Set.univ).preimage
        ((ι.commShiftIso n).hom.app G' ≫ g)))
      rw [Functor.FullyFaithful.map_preimage, Functor.map_zero] at h₁
      exact (cancel_epi ((ι.commShiftIso n).hom.app G')).1 (h₁.trans comp_zero.symm)
    · rw [Functor.map_zero]
      exact (cancel_epi ((ι.commShiftIso n).inv.app G')).1 ((h _).trans comp_zero.symm)
  have hG' : IsZeroDetecting G' := fun {F} h ↦ by
    have h₁ := hG.2 _ F.obj.property fun n g ↦ (hom n F).1 (h n) g
    exact (IsZero.iff_id_eq_zero F).2 (ι.map_injective (by
      rw [Functor.map_zero]; exact h₁.eq_of_src _ _))
  exact (exists_congr fun b ↦
    (WeakApproximability.standardTStructure_isLE_iff X Set.univ E' b).symm).trans
    ((BaseChange.exists_isLE_iff_hom_shift_neg_eq_zero X hXqc hXqs G'
      ((isCompactObject_iff_isCompactObject_obj (quasicoherentDerivedSupportedOn X Set.univ).ι
        G').2 hG.1) hG' E').trans
      (exists_congr fun i ↦ and_congr_right fun _ ↦ forall₂_congr fun t _ ↦ hom (-t) E'))

/-- **Proposition 6.2**, by
`DCAG.BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh` and
`DCAG.BaseChange.isRelativelyPerfect_of_isQuasiPerfect_of_isQcqsHom`. -/
theorem prop_stacky_all_coincide {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y) :
    (IsNoetherianSpace X → IsNoetherianSpace Y → IsProperHom f → DminusCoh Y E →
        (DCAG.RelativelyPerfect.IsRelativelyPerfect f E ↔ IsQuasiPerfect f E) ∧
          (DCAG.RelativelyPerfect.IsRelativelyPerfect f E → DbCoh Y E)) ∧
      (IsQcqsHom f → IsQuasiCompactSpace B S hS X.1 → Dqc Y E →
        DCAG.AlgebraicSpace.IsPseudoCoherent Y E →
        (∃ b : ℤ, E.IsLE b) → IsQuasiPerfect f E →
          DCAG.RelativelyPerfect.IsRelativelyPerfect f E) :=
  ⟨fun hX hY hf hE ↦ BaseChange.isRelativelyPerfect_iff_isQuasiPerfect_and_dbCoh f hX hY hf E hE,
    fun hf hXqc _ hpc ⟨_, hb⟩ hQ ↦ BaseChange.isRelativelyPerfect_of_isQuasiPerfect_of_isQcqsHom f
      hf hXqc
      hpc hb hQ⟩

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Remark 6.3**, by `DCAG.Invariance.dbCoh_of_isEquivalenceOn_transformOver`. -/
theorem rem_pseudocoherent_kernel_inducing_equiv_is_bounded (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : DminusCoh _ K) (h : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K)) :
    DbCoh _ K :=
  Invariance.dbCoh_of_isEquivalenceOn_transformOver f₁ f₂ hS'
    (BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂) hf₁ hK h

/-- **Lemma 6.5**, by
`DCAG.BaseChange.perf_iff_forall_dbCoh_tensorObj_push_residueRep`. -/
theorem lem_perfectness_via_coherence (X : BigFppfOver B S hS)
    [IsNoetherian ((BigFppfOver.toScheme B S hS).obj X)]
    (E : D B S hS (AlgebraicGeometry.yonedaSpace B S hS X))
    (hE : DbCoh _ E) :
    Perf _ E ↔ ∀ p : (BigFppfOver.toScheme B S hS).obj X, IsClosed ({p} : Set _) →
      letI i : Representative (AlgebraicGeometry.yonedaSpace B S hS X) :=
        schemePointRepresentative B S hS X p
      DbCoh _ (tensorObj E ((push i.hom).obj (IntegralTransform.structureObj i.space))) :=
  DCAG.BaseChange.perf_iff_forall_dbCoh_tensorObj_push_residueRep X hE

/-- **Lemma 6.7**, by
`DCAG.Perfectness.isOpen_setOf_exists_represents_perf_pull`. -/
theorem lem_perfect_locus_open {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (E : D B S hS X) (hE : DbCoh X E) :
    IsOpen {p : Pts X | ∃ s : Representative X, s.Represents p ∧
      Perf s.space ((pull s.hom).obj E)} :=
  DCAG.Perfectness.isOpen_setOf_exists_represents_perf_pull hX hE

/-- **Proposition 6.8**, by
`DCAG.BaseChange.isRelativelyPerfect_iff_transformOver_preserves_dbCoh`. -/
theorem prop_preservation_of_dbcoh (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hf₂ : IsProperHom f₂) (E : D B S hS (Limits.pullback f₁ f₂)) (hE : Dqc _ E)
    (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent _ E) :
    DCAG.RelativelyPerfect.IsRelativelyPerfect (pullback.fst f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, DbCoh Y₁ A → DbCoh Y₂ ((transformOver f₁ f₂ E).obj A) :=
  BaseChange.isRelativelyPerfect_iff_transformOver_preserves_dbCoh f₁ f₂ hS' hf₁ hf₂ E hE hE'

/-- **Remark 6.9**, by the parts of the remark in
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/BaseChange/CubeGenerators.lean`. -/
theorem rmk_fm_cube_pullback (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t) :
    (DCAG.AlgebraicSpace.IsQuasiAffineHom (pullback.fst f₁ t) ∧
      DCAG.AlgebraicSpace.IsQuasiAffineHom (pullback.fst f₂ t) ∧
        DCAG.AlgebraicSpace.IsQuasiAffineHom (cubeMap f₁ f₂ t)) ∧
      (IsNoetherianSpace Y₁ ∧ IsNoetherianSpace Y₂ ∧
        IsNoetherianSpace (Limits.pullback f₁ f₂) ∧ IsNoetherianSpace (Limits.pullback f₁ t) ∧
        IsNoetherianSpace (Limits.pullback f₂ t) ∧
        IsNoetherianSpace (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))) ∧
      (∃ G₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2,
        IsCompactGeneratorQc G₁) ∧
      (∃ G₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2,
        IsCompactGeneratorQc G₂) ∧
      ∀ (G₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2)
        (G₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2),
        IsCompactGeneratorQc G₁ → IsCompactGeneratorQc G₂ →
        letI G := (tensorQcRight ((pullQc (pullback.snd f₁ f₂)).obj G₂)).obj
          ((pullQc (pullback.fst f₁ f₂)).obj G₁)
        IsCompactGeneratorQc G ∧ IsCompactGeneratorQc ((pullQc (pullback.fst f₁ t)).obj G₁) ∧
          IsCompactGeneratorQc ((pullQc (pullback.fst f₂ t)).obj G₂) ∧
          IsCompactGeneratorQc ((pullQc (cubeMap f₁ f₂ t)).obj G) :=
  have hC : BaseChange.IsFMCubeSetup (Equivalence.setupCube f₁ f₂ t) :=
    ⟨hT, hS', hf₁, hfl₁, hf₂, hfl₂⟩
  ⟨⟨BaseChange.isQuasiAffineHom_t₁ (C := Equivalence.setupCube f₁ f₂ t) ht,
      BaseChange.isQuasiAffineHom_t₂ (C := Equivalence.setupCube f₁ f₂ t) ht,
      BaseChange.isQuasiAffineHom_t' (C := Equivalence.setupCube f₁ f₂ t) ht⟩,
    ⟨BaseChange.isNoetherianSpace_Y₁ hC, BaseChange.isNoetherianSpace_Y₂ hC,
      BaseChange.isNoetherianSpace_Y₁₂ hC, BaseChange.isNoetherianSpace_Y₁T hC,
      BaseChange.isNoetherianSpace_Y₂T hC, BaseChange.isNoetherianSpace_Y₁₂T hC⟩,
    BaseChange.exists_isCompactGeneratorQc_Y₁ hC,
    BaseChange.exists_isCompactGeneratorQc_Y₂ hC, fun _ _ h₁ h₂ ↦
    ⟨BaseChange.isCompactGeneratorQc_tensor_Y₁₂ hC h₁ h₂,
      BaseChange.isCompactGeneratorQc_pull_t₁ hC ht h₁,
      BaseChange.isCompactGeneratorQc_pull_t₂ hC ht h₂,
      BaseChange.isCompactGeneratorQc_pull_t' hC ht h₁ h₂⟩⟩

/-- **Lemma 6.10**, by `DCAG.Mates.torIndependent_of_isFlat_or_isFlat` and
`DCAG.BaseChange.isTorIndependentSquare_cube_faces_of_isFlatHom`. -/
theorem lem_fm_cube_locally_finite_tor_dimension :
    (∀ {W P Q X : AlgebraicSpaces B S hS} {p : W ⟶ P} {q : W ⟶ Q} {a : P ⟶ X} {b : Q ⟶ X},
        IsPullback p q a b → IsFlatHom a ∨ IsFlatHom b → BaseChange.IsTorIndependentSquare p q a b)
          ∧
      (IsFlatHom f₁ → IsFlatHom f₂ → BaseChange.CubeFacesTorIndependent f₁ f₂ t) :=
  ⟨fun sq h ↦ ⟨sq, Mates.torIndependent_of_isFlat_or_isFlat _ _ h⟩,
    fun h₁ h₂ ↦ BaseChange.isTorIndependentSquare_cube_faces_of_isFlatHom h₁ h₂ t⟩

/-- **Lemma 6.11**, by
`DCAG.BaseChange.exists_iso_app_eq_transformPullMap`. -/
theorem lem_fm_cube_flat_base_change_natural_isomorphism (hfl : IsFlatHom (pullback.snd f₁ f₂))
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory) :
    ∃ α : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⋙
        pullQc (pullback.fst f₂ t) ≅
      pullQc (pullback.fst f₁ t) ⋙ BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K),
      ∀ E, (α.hom.app E).hom =
        BaseChange.transformPullMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj :=
  BaseChange.exists_iso_app_eq_transformPullMap (Equivalence.setupCube f₁ f₂ t) K hfl

/-- **Lemma 6.12**, by `DCAG.BaseChange.dbCohSupported_push_of_isProper`. -/
theorem lem_pushforward_coherent_support_is_image {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (Z : Set (Pts Y)) (hZc : IsClosed Z)
    (E : D B S hS Y) (hE : AlgebraicSpace.DbCohSupported Y Z E) :
    AlgebraicSpace.DbCohSupported X (ptsMap f '' Z) ((push f).obj E) :=
  BaseChange.dbCohSupported_push_of_isProper f hX hf hZc hE

/-- **Lemma 6.13**, by
`DCAG.BaseChange.baseChangeKernel_trivial_of_not_mem_image_supp`. -/
theorem lem_reflecting_bounded_pseudocoherence_perfectness_trivial_case
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : Dqc _ K) (p : Pts S')
    (hp : p ∉ ptsMap (pullback.fst f₁ f₂ ≫ f₁) '' supp _ K) (x : Representative S')
    (hx : x.Represents p) :
    IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      IsZero (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K) ∧
      ∀ E : D B S hS (Limits.pullback f₁ x.hom), Dqc _ E →
        IsZero ((DCAG.IntegralTransform.fibreTransform f₁ f₂ x.hom K).obj E) :=
  BaseChange.baseChangeKernel_trivial_of_not_mem_image_supp f₁ f₂ K hK p hp x hx

-- AxiomMath proves these properties again; this choice makes the terms independent of imports.
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Lemma 6.14**, by
`DCAG.BaseChange.exists_isTriangulated_lift_transformOver_of_isQuasiAffineHom`. -/
theorem lem_induced_dbcoh_perf_preservation_upon_pullback_with_t_affine
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DminusCoh _ K) :
    letI Φ : D B S hS (Limits.pullback f₁ t) ⥤ D B S hS (Limits.pullback f₂ t) :=
      transformOver (pullback.snd f₁ t) (pullback.snd f₂ t)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)
    letI : Φ.CommShift ℤ := instCommShiftTransformOver _ _ _
    (IsRelPerfOverFst f₁ f₂ K → ∃ h : ∀ A, DbCoh _ A → DbCoh _ (Φ.obj A),
        ((DbCoh _).lift ((DbCoh _).ι ⋙ Φ) fun A ↦ h A.obj A.property).IsTriangulated) ∧
      (IsRelPerfOverSnd f₁ f₂ K → ∃ h : ∀ A, Perf _ A → Perf _ (Φ.obj A),
        ((Perf _).lift ((Perf _).ι ⋙ Φ) fun A ↦ h A.obj A.property).IsTriangulated) :=
  BaseChange.exists_isTriangulated_lift_transformOver_of_isQuasiAffineHom f₁ f₂ t hS' hT hf₁
    hfl₁ hf₂ hfl₂ ht hK

/-- **Proposition 6.15 (1)**, by
`DCAG.BaseChange.isRelPerfOver_of_faithfullyFlat_baseChangeKernel`. -/
theorem prop_reflecting_bounded_pseudocoherence_perfectness1 (ht : IsFlatHom t)
    (ht' : IsSurjective B S hS t.hom) (K : D B S hS (Limits.pullback f₁ f₂)) (hK : Dqc _ K) :
    (IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
      (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K) →
        IsRelPerfOverFst f₁ f₂ K) ∧
      (IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
        (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K) →
        IsRelPerfOverSnd f₁ f₂ K) :=
  BaseChange.isRelPerfOver_of_faithfullyFlat_baseChangeKernel f₁ f₂ t ht ht' hK

/-- **Proposition 6.15 (2)**, by `DCAG.BaseChange.isRelPerfOverFst_of_fibres` and
`DCAG.BaseChange.isRelPerfOverSnd_of_fibres`. -/
theorem prop_reflecting_bounded_pseudocoherence_perfectness2 (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : DbCoh _ K) :
    (IsFlatHom f₂ →
        (∀ x : Representative S', IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) →
        IsRelPerfOverFst f₁ f₂ K) ∧
      (IsFlatHom f₁ →
        (∀ x : Representative S', IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) →
        IsRelPerfOverSnd f₁ f₂ K) :=
  ⟨fun hfl₂ h ↦ DCAG.BaseChange.isRelPerfOverFst_of_fibres f₁ f₂ hS' hf₁ hf₂ hfl₂ hK h,
    fun hfl₁ h ↦ DCAG.BaseChange.isRelPerfOverSnd_of_fibres f₁ f₂ hS' hf₁ hfl₁ hf₂ hK h⟩

/-- **Proposition 6.15 (3)**, by `DCAG.BaseChange.isRelPerfOverFst_of_closedFibres` and
`DCAG.BaseChange.isRelPerfOverSnd_of_closedFibres`. -/
theorem prop_reflecting_bounded_pseudocoherence_perfectness3 (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : DbCoh _ K) :
    (IsFlatHom f₂ →
        (∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) →
        IsRelPerfOverFst f₁ f₂ K) ∧
      (IsFlatHom f₁ →
        (∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
            (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K)) →
        IsRelPerfOverSnd f₁ f₂ K) :=
  ⟨fun hfl₂ h ↦ BaseChange.isRelPerfOverFst_of_closedFibres f₁ f₂ hS' hf₁ hf₂ hfl₂ hK h,
    fun hfl₁ h ↦ BaseChange.isRelPerfOverSnd_of_closedFibres f₁ f₂ hS' hf₁ hfl₁ hf₂ hK h⟩

/-- **Theorem 6.16**, by
`DCAG.BaseChange.isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae` and
`DCAG.BaseChange.isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae`. -/
theorem thm_bounded_pseudocoherence_perfectness_faithfully_flat_affine
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    (IsFlatHom f₂ →
        List.TFAE
          [IsRelPerfOverFst f₁ f₂ K,
            ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
              DCAG.AlgebraicSpace.IsQuasiAffineHom t → IsRelPerfOverFst (pullback.snd f₁ t)
                (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K),
            ∀ x : Representative S',
              IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
              IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
              IsRelPerfOverFst (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
              IsSurjective B S hS t.hom ∧ IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)]) ∧
      (IsFlatHom f₁ →
        List.TFAE
          [IsRelPerfOverSnd f₁ f₂ K,
            ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
              DCAG.AlgebraicSpace.IsQuasiAffineHom t → IsRelPerfOverSnd (pullback.snd f₁ t)
                (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K),
            ∀ x : Representative S',
              IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∀ p : Pts S', IsClosedPt p → ∀ x : Representative S', x.Represents p →
              IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
              IsRelPerfOverSnd (pullback.snd f₁ x.hom) (pullback.snd f₂ x.hom)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ x.hom K),
            ∃ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T ∧ IsFlatHom t ∧
              IsSurjective B S hS t.hom ∧ IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
                (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)]) :=
  ⟨fun hfl₂ ↦ BaseChange.isRelPerfOverFst_baseChangeKernel_quasiAffine_tfae f₁ f₂ hS' hf₁ hf₂
    hfl₂ hK,
    fun hfl₁ ↦
      BaseChange.isRelPerfOverSnd_baseChangeKernel_quasiAffine_tfae f₁ f₂ hS' hf₁ hfl₁ hf₂ hK⟩

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Example 6.17**, by
`DCAG.BaseChange.isRelPerfOver_baseChangeKernel_and_not_isRelPerfOver`. -/
theorem ex_relative_perf_counterexample (p : ℕ+ → ℕ)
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
    DminusCoh _ K ∧
      (∀ x : Representative Z,
        ((∀ n, ¬ x.Represents (AlgebraicSpace.ofHom (t n)).point) →
          Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space)) ∧
        (∀ n, x.Represents (AlgebraicSpace.ofHom (t n)).point →
          Nonempty ((pull x.hom).obj K ≅ IntegralTransform.structureObj x.space ⊞
            ((IntegralTransform.structureObj x.space)⟦(n : ℤ)⟧ ⊞
              (IntegralTransform.structureObj x.space)⟦(n + 1 : ℤ)⟧))) ∧
        DbCoh x.space ((pull x.hom).obj K) ∧
        IsRelPerfOverFst (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (DCAG.IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom K') ∧
        IsRelPerfOverSnd (pullback.snd (𝟙 _) x.hom) (pullback.snd (𝟙 _) x.hom)
          (DCAG.IntegralTransform.baseChangeKernel (𝟙 _) (𝟙 _) x.hom K')) ∧
      (¬ ∃ a : ℤ, K.IsGE a) ∧
      ¬ IsRelPerfOverFst (𝟙 _) (𝟙 _) K' ∧ ¬ IsRelPerfOverSnd (𝟙 _) (𝟙 _) K' := by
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
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := BaseChange.isRelPerfOver_baseChangeKernel_and_not_isRelPerfOver B
    hp
  refine ⟨Invariance.dminusCoh_of_iso e.symm h₁, fun x ↦ ?_, ?_, fun h ↦ h₄
    (RelativelyPerfect.isRelativelyPerfect_of_iso e' h), fun h ↦ h₅
      (RelativelyPerfect.isRelativelyPerfect_of_iso e' h)⟩
  · obtain ⟨g₁, g₂, g₃, g₄, g₅⟩ := h₂ x
    let ex := (pull x.hom).mapIso e
    let ex' := (pull (cubeMap (𝟙 (BaseChange.specIntSpace B)) (𝟙 _) x.hom)).mapIso e'
    exact ⟨fun h ↦ (g₁ h).map (ex ≪≫ ·), fun n h ↦ (g₂ n h).map (ex ≪≫ ·),
      ⟨Perfectness.dbqc_of_iso ex.symm g₃.1, isPseudoCoherent_of_iso ex.symm g₃.2⟩,
      RelativelyPerfect.isRelativelyPerfect_of_iso ex'.symm g₄,
      RelativelyPerfect.isRelativelyPerfect_of_iso ex'.symm g₅⟩
  · rintro ⟨a, ha⟩
    obtain ⟨n, hn⟩ := hlt a
    have ha' : (BaseChange.primeSkyscraperSum B p).IsGE a :=
      DerivedCategory.TStructure.t.isGE_of_iso e a
    exact h₃ n ((DerivedCategory.isGE_iff _ _).1 ha' _ hn)

/-- **Corollary 6.18**, by
`DCAG.BaseChange.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace`. -/
theorem cor_noetherian_base_change_for_relative_perfectness (hS' : IsNoetherianSpace S')
    (hT : IsNoetherianSpace T) (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : Dqc _ K) :
    (IsFlatHom f₂ → IsRelPerfOverFst f₁ f₂ K →
        IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      (IsFlatHom f₁ → IsRelPerfOverSnd f₁ f₂ K →
        IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t K)) :=
  have h := BaseChange.isRelPerfOver_baseChangeKernel_of_isNoetherianSpace f₁ f₂ t hS' hT hf₁ hf₂
  ⟨fun hfl₂ ↦ h.1 hfl₂ K hK, fun hfl₁ ↦ h.2 hfl₁ K hK⟩

end Cube

attribute [local instance] sheafTensor_additive_inverseImageRingedSite_over
  sheafTensor_obj_additive_inverseImageRingedSite_over
  hasMapBifunctor_sheafTensor_inverseImageRingedSite_over
  RingedSite.sliceHasSheafify RingedSite.sliceWEqualsLocallyBijective in
/-- **Remark 6.19**, by
`DCAG.RelativelyPerfect.isPerfectRelativeToCanonical_iff_isRelativelyPerfect`. -/
theorem rem_comparison_stacks_project {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hf : IsFlat B S hS f.hom) (hf' : IsLocallyOfFinitePresentation B S hS f.hom)
    (E : D B S hS Y) (hE : DCAG.AlgebraicSpace.IsPseudoCoherent Y E) :
    IsPerfectRelativeToCanonical.{u, u + 1, u + 1} B S hS f hf hf' E ↔
      DCAG.RelativelyPerfect.IsRelativelyPerfect f E :=
  isPerfectRelativeToCanonical_iff_isRelativelyPerfect f hXqc hXqs hYqc hYqs hf hf' hE

end GL26
