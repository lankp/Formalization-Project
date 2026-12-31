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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.DerivedFibreSupport
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Properness.PreservesPerfect
import TopicsForDerivedCategoriesInGeometry.Duality.ShriekCoherent
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.EtaleLocality
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.AffineLineCounterexample
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Bounded
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.CompactGenerator
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.DualQuasiPerfect
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.InternalHomIndependence
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Involution
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Shriek
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.SmallCoproducts
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.Zero

/-!
# Relatively quasi-perfect complexes: the solution of the comparator for [GL26]

The statements of `preprints/Full/GL26.lean` on relatively quasi-perfect complexes (Section 5),
proved from the library's tagged theorems.  This is a part of the solution module
`Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.Duality DCAG.IntegralTransform
  DCAG.RelativelyPerfect DCAG.RelativelyQuasiPerfect
open DCAG.IntegralTransform (structureQcObj)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 5.2**, by
`DCAG.RelativelyPerfect.isQuasiPerfectHom_iff_isQuasiPerfect_structureDerived`. -/
theorem rmk_quasi_perfect_morphisms {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) :
    IsQuasiPerfectHom f ↔ IsQuasiPerfect f (IntegralTransform.structureObj Y) :=
  DCAG.RelativelyPerfect.isQuasiPerfectHom_iff_isQuasiPerfect_structureDerived f

/-- **Lemma 5.3**, by `DCAG.RelativelyQuasiPerfect.isQuasiPerfect_tensorObj_of_perf`,
`DCAG.RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE` and
`DCAG.RelativelyQuasiPerfect.dbCoh_sheafHomObj_upperTimes_structureQcObj`. -/
theorem lem_quasi_perfect_bounded {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : D B S hS Y)
    (hE : IsQuasiPerfect f E) :
    (∀ Q : D B S hS Y, Perf Y Q → IsQuasiPerfect f (tensorObj E Q)) ∧
      (DCAG.AlgebraicSpace.IsPseudoCoherent Y E →
        (∀ P : (Dqc X).FullSubcategory, Dbqc X P.obj →
          Dbqc Y (sheafHomObj E ((upperTimes f hf).obj P).obj)) ∧
        (IsNoetherianSpace Y →
          DerivedCategoryB.derivedCategoryB (coh Y)
            ((upperTimes f hf).obj (structureQcObj X)).obj →
          DCAG.AlgebraicSpace.IsPseudoCoherent Y
            (sheafHomObj E ((upperTimes f hf).obj (structureQcObj X)).obj) ∧
            DbCoh Y (sheafHomObj E ((upperTimes f hf).obj (structureQcObj X)).obj))) :=
  ⟨fun Q hQ ↦ RelativelyQuasiPerfect.isQuasiPerfect_tensorObj_of_perf f hE hQ, fun hpc ↦
    ⟨fun P hP ↦ by
      obtain ⟨⟨⟨a, ha⟩, b, hb⟩, -⟩ := hP
      exact RelativelyQuasiPerfect.dbqc_sheafHomObj_upperTimes_of_isGE_of_isLE f hf hXqc hE hpc P
        ((DerivedCategory.isGE_iff _ _).2 ha) ((DerivedCategory.isLE_iff _ _).2 hb),
    fun hY hω ↦
      have h := RelativelyQuasiPerfect.dbCoh_sheafHomObj_upperTimes_structureQcObj f hf hXqc hE
        hpc hY hω
      ⟨h.2, h⟩⟩⟩

/-- **Lemma 5.4**, by `DCAG.RelativelyQuasiPerfect.isCompactGeneratorQc_boxObj`. -/
theorem lem_neeman2023cor5_10 {T Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ T) (f₂ : Y₂ ⟶ T)
    (hTqc : IsQuasiCompactSpace B S hS T.1) (hTqs : IsQuasiSeparatedSpace T)
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsQuasiSeparatedSpace Y₂)
    (P₁ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₁.1 Y₁.2)
    (P₂ : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y₂.1 Y₂.2)
    (hP₁ : IsCompactGeneratorQc P₁) (hP₂ : IsCompactGeneratorQc P₂) :
    IsCompactGeneratorQc ((tensorQcRight ((pullQc (pullback.snd f₁ f₂)).obj P₂)).obj
      ((pullQc (pullback.fst f₁ f₂)).obj P₁)) :=
  (isCompactGeneratorQc_boxObj f₁ f₂ hTqc hTqs hY₁qc hY₁qs hY₂qc hY₂qs P₁ P₂ hP₁
    hP₂).choose_spec

/-- **Proposition 5.6**, by
`DCAG.RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj`. -/
theorem prop_preservation_of_perfect {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
    (f₂ : Y₂ ⟶ S') (hS'qc : IsQuasiCompactSpace B S hS S'.1)
    (hS'qs : IsQuasiSeparatedSpace S')
    (hY₁qc : IsQuasiCompactSpace B S hS Y₁.1) (hY₁qs : IsQuasiSeparatedSpace Y₁)
    (hY₂qc : IsQuasiCompactSpace B S hS Y₂.1) (hY₂qs : IsQuasiSeparatedSpace Y₂)
    (E : D B S hS (Limits.pullback f₁ f₂)) (hE : Dqc _ E) :
    IsQuasiPerfect (pullback.snd f₁ f₂) E ↔
      ∀ A : D B S hS Y₁, Perf Y₁ A → Perf Y₂ ((transformOver f₁ f₂ E).obj A) :=
  RelativelyQuasiPerfect.isQuasiPerfect_snd_iff_perf_transformOver_obj f₁ f₂ hS'qc hS'qs
    hY₁qc hY₁qs hY₂qc hY₂qs E hE

/-- **Lemma 5.7**, by `DCAG.BaseChange.isQuasiPerfect_of_isRelativelyPerfect`. -/
theorem lem_f_perf_implies_perf_preserved {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (E : D B S hS Y) (hE : DCAG.AlgebraicSpace.IsPseudoCoherent Y E)
    (hE' : DCAG.RelativelyPerfect.IsRelativelyPerfect f E) :
    IsQuasiPerfect f E :=
  BaseChange.isQuasiPerfect_of_isRelativelyPerfect f hX hY hf hE hE'

open Polynomial in
/-- **Example 5.8**, by
`DCAG.RelativelyQuasiPerfect.isRelativelyPerfect_structureObj_of_fieldSpace` and
`DCAG.RelativelyQuasiPerfect.not_isProperHom_and_not_isQuasiPerfect_affineLineHom`. -/
theorem ex_relative_perfect_and_quasi_do_not_coincide (k : Type u) [Field k]
    (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S)
    (hA : B.Contains (Spec (.of k[X]))) :
    (∀ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ AlgebraicSpace.fieldSpace hS hk σ),
        DCAG.RelativelyPerfect.IsRelativelyPerfect f (IntegralTransform.structureObj Y)) ∧
      letI A : BigFppfOver B S hS :=
        Over.mk (⟨Spec.map (CommRingCat.ofHom (C : k →+* k[X])) ≫ σ⟩ : B.obj hA ⟶ B.obj hS)
      ∀ g : A ⟶ AlgebraicSpace.fieldObject hS hk σ,
        (BigFppfOver.toScheme B S hS).map g = Spec.map (CommRingCat.ofHom (C : k →+* k[X])) →
        ¬ IsProperHom (representedSpaceMap B S hS g) ∧
          ¬ IsQuasiPerfect (representedSpaceMap B S hS g)
              (IntegralTransform.structureObj (AlgebraicGeometry.yonedaSpace B S hS A)) :=
  ⟨fun Y f ↦ isRelativelyPerfect_structureObj_of_fieldSpace hk σ f, fun g hg ↦ by
    obtain rfl : g = affineLineObjectHom hk σ := (BigFppfOver.toScheme B S hS).map_injective hg
    exact not_isProperHom_and_not_isQuasiPerfect_affineLineHom hk σ⟩

/-- **Lemma 5.9**, by `DCAG.RelativelyQuasiPerfect.pushQcQcHomUpperTimesIso`. -/
theorem lem_neeman23lem5_3 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory}
    (adjE : tensorQcRight E ⊣ H) {H' : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory}
    (adjE' : tensorQcRight ((pushQc f hf.qc hf.qs).obj E) ⊣ H') :
    Nonempty (upperTimes f hf ⋙ H ⋙ pushQc f hf.qc hf.qs ≅ H') :=
  ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (adjE.rightAdjointUniq
      (tensorQcRightQcHomAdj (coheratorAdj Y hf.srcQc hf.srcQs) E)) _) ≪≫
    RelativelyQuasiPerfect.pushQcQcHomUpperTimesIso f hf
      (coheratorAdj X hXqc hf.tgtQs) _ E ≪≫
      (tensorQcRightQcHomAdj (coheratorAdj X hXqc hf.tgtQs) _).rightAdjointUniq adjE'⟩

/-- **Lemma 5.10**, by `DCAG.RelativelyQuasiPerfect.isQuasiPerfect_qcHom_upperTimes`. -/
theorem lem_Ballard_relative_perf_implies_dual_is_such {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    (hE : IsQuasiPerfect f E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (P : (Dqc X).FullSubcategory) (hP : Perf X P.obj) :
    IsQuasiPerfect f (H.obj ((upperTimes f hf).obj P)).obj :=
  RelativelyQuasiPerfect.isQuasiPerfect_of_iso ((Dqc Y).ι.mapIso (((tensorQcRightQcHomAdj
      (coheratorAdj Y hf.srcQc hf.srcQs) E).rightAdjointUniq adjE).app _))
    (RelativelyQuasiPerfect.isQuasiPerfect_qcHom_upperTimes f hf hXqc _ hE hE' P hP)

/-- **Lemma 5.11**, by
`RelativelyQuasiPerfect.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom`. -/
theorem lem_f_quasi_perfect_via_small_coproducts {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H) :
    IsQuasiPerfect f E.obj ↔
      ∀ J : Type u, PreservesColimitsOfShape (Discrete J) (upperTimes f hf ⋙ H) := by
  have e := Functor.isoWhiskerLeft (upperTimes f hf) ((tensorQcRightQcHomAdj (coheratorAdj Y
    hf.srcQc hf.srcQs) E).rightAdjointUniq adjE)
  exact (RelativelyQuasiPerfect.isQuasiPerfect_iff_preservesCoproducts_upperTimes_comp_qcHom f hf _
    E
    hXqc).trans (forall_congr' fun J ↦ ⟨fun _ ↦ preservesColimitsOfShape_of_natIso e,
      fun _ ↦ preservesColimitsOfShape_of_natIso e.symm⟩)

/-- **Proposition 5.12**, by
`DCAG.RelativelyQuasiPerfect.exists_tensorComparisonQc_of_isQuasiPerfect`. -/
theorem prop_stacky_f_perf_gives_iso_between_uppershriek_and_pullback_up_to_tensor
    {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (hf : IsQcqsHom f)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    (hE : IsQuasiPerfect f E.obj)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQc E ⊣ H) :
    ∃ c : ∀ G A : (Dqc X).FullSubcategory,
        (tensorQcRight ((pullQc f).obj A)).obj (H.obj ((upperTimes f hf).obj G)) ⟶
          H.obj ((upperTimes f hf).obj ((tensorQcRight A).obj G)),
      (∀ G A c', c' = c G A ↔
        smallEtaleProjectionFormulaMap B S hS f
            ((tensorQc E).obj (H.obj ((upperTimes f hf).obj G))).obj A.obj ≫
          (push f).map ((smallEtaleDerivedTensorAssociator Y E.obj
              (H.obj ((upperTimes f hf).obj G)).obj ((pull f).obj A.obj)).hom ≫
            ((tensorQc E).map c' ≫ adjE.counit.app _).hom) ≫
          ((upperTimesAdj f hf).counit.app _).hom =
        ((tensorQcRight A).map ((pushQc f hf.qc hf.qs).map (adjE.counit.app _) ≫
          (upperTimesAdj f hf).counit.app G)).hom) ∧
      (∀ {G G' : (Dqc X).FullSubcategory} (g : G ⟶ G') (A : (Dqc X).FullSubcategory),
        (tensorQcRight ((pullQc f).obj A)).map (H.map ((upperTimes f hf).map g)) ≫ c G' A =
          c G A ≫ H.map ((upperTimes f hf).map ((tensorQcRight A).map g))) ∧
      (∀ (G : (Dqc X).FullSubcategory) {A A' : (Dqc X).FullSubcategory} (a : A ⟶ A'),
        (tensorQc (H.obj ((upperTimes f hf).obj G))).map ((pullQc f).map a) ≫ c G A' =
          c G A ≫ H.map ((upperTimes f hf).map ((tensorQc G).map a))) ∧
      ∀ G A, IsIso (c G A) :=
  DCAG.RelativelyQuasiPerfect.exists_tensorComparisonQc_of_isQuasiPerfect f hf hXqc E hE
    adjE

/-- **Lemma 5.13**, by `DCAG.RelativelyQuasiPerfect.isZero_iff_isZero_push_tensorObj`. -/
theorem lem_zero_iff_pushforward_zero {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f)
    (P : Space.QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) (hP : IsCompactGeneratorQc P)
    (E : D B S hS Y) (hE : Dqc Y E) :
    IsZero E ↔ IsZero ((push f).obj (tensorObj E (qcObj P))) :=
  RelativelyQuasiPerfect.isZero_iff_isZero_push_tensorObj f hf P hP E hE

/-- **Lemma 5.14**, by `DCAG.RelativelyQuasiPerfect.exists_isGE_upperShriek_obj`. -/
theorem lem_upper_shriek_preserves_Dplusqc {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsSeparated B S hS f.hom)
    (hf' : IsFinitePresentation B S hS f.hom) (c : DCAG.Duality.Compactification f)
    (E : (Dqc X).FullSubcategory) (hE : DplusQc X E.obj) :
    DplusQc Y ((upperShriek c hX.1 hX.2.1).obj E).obj := by
  obtain ⟨⟨a, ha⟩, -⟩ := hE
  obtain ⟨b, hb⟩ := RelativelyQuasiPerfect.exists_isGE_upperShriek_obj
    ⟨hY, hX, hf, hf'⟩ c E
    ⟨a, (DerivedCategory.isGE_iff _ _).2 ha⟩
  exact ⟨⟨b, (DerivedCategory.isGE_iff _ _).1 hb⟩, ObjectProperty.FullSubcategory.property _⟩

/-- **Lemma 5.15**, by `DCAG.Duality.dplusCoh_upperShriek_obj`. -/
theorem lem_upper_shriek_coherent_cohomology {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsSeparated B S hS f.hom)
    (hf' : IsFinitePresentation B S hS f.hom) (c : DCAG.Duality.Compactification f)
    (E : (Dqc X).FullSubcategory) (hE : AlgebraicSpace.DplusCoh X E.obj) :
    AlgebraicSpace.DplusCoh Y ((upperShriek c hX.1 hX.2.1).obj E).obj :=
  DCAG.Duality.dplusCoh_upperShriek_obj ⟨hY, hX, hf, hf'⟩ c E hE

/-- **Proposition 5.16**, by
`DCAG.RelativelyQuasiPerfect.isIso_bidualNu_of_isQuasiPerfect`. -/
theorem prop_ballard_quasi_perfect_involution {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (E : (Dqc Y).FullSubcategory) (hE : IsQuasiPerfect f E.obj)
    {H H' : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (adjH : tensorQcRight (H.obj ((upperTimes f hf).obj (structureQcObj X))) ⊣ H')
    (ν : E ⟶ H'.obj ((upperTimes f hf).obj (structureQcObj X)))
    (hν : (tensorQcRight (H.obj ((upperTimes f hf).obj (structureQcObj X)))).map ν ≫
        adjH.counit.app _ =
      ObjectProperty.homMk (((tensorBraiding Y).hom.app E.obj).app
        (H.obj ((upperTimes f hf).obj (structureQcObj X))).obj) ≫ adjE.counit.app _) :
    IsIso ν := by
  let aY := coheratorAdj Y hf.srcQc hf.srcQs
  obtain rfl : ν = Reflexivity.qcReflexMapOfAdj adjE _ adjH :=
    (adjH.homEquiv _ _).symm.injective ((adjH.homEquiv_counit _ _ _).trans
      (hν.trans (Equiv.symm_apply_apply _ _).symm))
  obtain ⟨e, he⟩ := DCAG.RelativelyQuasiPerfect.exists_qcReflexMapOfAdj_comp_eq adjE
    (tensorQcRightQcHomAdj aY E) adjH (tensorQcRightQcHomAdj aY _)
  have h : IsIso (Reflexivity.qcReflexMapOfAdj adjE _ adjH ≫ e.hom) :=
    he ▸ RelativelyQuasiPerfect.isIso_bidualNu_of_isQuasiPerfect f hf aY E hE
  exact IsIso.of_isIso_comp_right _ e.hom

/-- **Theorem 5.18**, by
`DCAG.RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor`. -/
theorem thm_adjoint_dqc_for_f_quasi_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsQcqsHom f) (hXqc : IsQuasiCompactSpace B S hS X.1) (E : (Dqc Y).FullSubcategory)
    (hE : IsQuasiPerfect f E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H) :
    Nonempty (tensorQcRight (H.obj ((upperTimes f hf).obj (structureQcObj X))) ⋙
      pushQc f hf.qc hf.qs ⊣ pullQc f ⋙ tensorQc E) :=
  ⟨(RelativelyQuasiPerfect.pushTensorQcHomDualizingAdjPullTensor f hf hXqc
      (coheratorAdj Y hf.srcQc hf.srcQs) E hE hE').ofNatIsoLeft
    (Functor.isoWhiskerRight (RelativelyQuasiPerfect.tensorQcRightMapIso (((tensorQcRightQcHomAdj
      (coheratorAdj Y hf.srcQc hf.srcQs) E).rightAdjointUniq adjE).app _)) _)⟩

end GL26
