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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Coherent
import TopicsForDerivedCategoriesInGeometry.BaseChange.Properness.CoherentTestObjects
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.AdjointBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.DescentAscent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.DescentClosedFibres
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.DescentFaithfullyFlat
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Induced
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree

/-!
# Full faithfulness and equivalences: the solution of the comparator for [GL26]

The statements of `preprints/Full/GL26.lean` on full faithfulness and equivalences (Section 10),
proved from the library's tagged theorems.  This is a part of the solution module
`Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.Duality DCAG.IntegralTransform DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 10.8** (`rem:closed_point_finite_type`), by
`DCAG.BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt`. -/
theorem rem_closed_point_finite_type {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (p : Pts X) (hp : IsClosedPt p) :
    ∃ t : Representative X, t.Represents p ∧ IsFiniteTypeHom t.hom :=
  BaseChange.exists_representative_isFiniteTypeHom_of_isClosedPt B S hS hX p hp

section Descent

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Lemma 10.9**, by `DCAG.Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf`. -/
theorem lem_equivalences_induced (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
    (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        FullyFaithfulOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] ∧
    List.TFAE
      [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] :=
  have h := Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf f₁ f₂ hS'
    (BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂) hf₁ hf₂ K hK h₁ h₂
  ⟨h false, h true⟩

/-- **Lemma 10.9**, the last sentence, by
`DCAG.Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf_generator`. -/
theorem lem_equivalences_induced_generator (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory) (hK : DbCoh _ K.obj)
    (_h₁ : IsRelPerfOverFst f₁ f₂ K.obj) (h₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {R : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (adj : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
      hp₂.qc hp₂.qs K ⊣ R)
    (G₁ : (Dqc Y₁).FullSubcategory) (hG₁ : IsCompactGeneratorQc G₁)
    (G₂ : (Dqc Y₂).FullSubcategory) (hG₂ : IsCompactGeneratorQc G₂) :
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).Full ∧
        (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).Faithful ↔
      IsIso (adj.unit.app G₁)) ∧
    ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂.qc hp₂.qs K).IsEquivalence ↔
      IsIso (adj.unit.app G₁) ∧ IsIso (adj.counit.app G₂)) :=
  Equivalence.tfae_fFOrEquivOn_dqc_dbCoh_perf_generator f₁ f₂
    (BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂) hf₁ K hK.2 h₂ hp₂ adj
    (Equivalence.isCompactAb_and_isZeroDetecting hG₁).1
    (Equivalence.isCompactAb_and_isZeroDetecting hG₁).2
    (Equivalence.isCompactAb_and_isZeroDetecting hG₂).1
    (Equivalence.isCompactAb_and_isZeroDetecting hG₂).2

/-- **Remark 10.10**, by `DCAG.Invariance.isEquivalenceOn_transformOver_tfae`. -/
theorem remark_10_10 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂)) (hK : DbCoh _ K) :
    List.TFAE
      [IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ K),
        IsEquivalenceOn (Perf Y₁) (Perf Y₂) (transformOver f₁ f₂ K)] := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hP := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂
    (BaseChange.isProperHom_snd hf₁)
  have h := (BaseChange.dbCoh_iff_of_isNoetherian hP K).1 hK
  have h' := Invariance.isEquivalenceOn_transformOver_tfae f₁ f₂ hY₁ hY₂ hf₁ hf₂
    (K := K) ⟨h.1.2, fun i ↦ ⟨(h.2 i).1, (h.2 i).2⟩⟩
  tfae_have 1 ↔ 2 := h'.out 1 3
  tfae_have 1 ↔ 3 := h'.out 1 4
  tfae_finish

/-- **Proposition 10.11**, by
`DCAG.Equivalence.descent_dbCoh_quasiAffine_faithfullyFlat`. -/
theorem prop_descent1 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hT : IsNoetherianSpace T)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t) (htfl : IsFlatHom t)
    (hts : IsSurjective B S hS t.hom) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) :=
  have h := Equivalence.descent_dbCoh_quasiAffine_faithfullyFlat f₁ f₂ t hS' hT hf₁ hfl₁ hf₂
    hfl₂ ht htfl hts K hK hK' h₁ h₂
  ⟨h false, h true⟩

/-- **Proposition 10.11**, by `DCAG.Equivalence.descent_dbCoh_closedFibres`. -/
theorem prop_descent2_closed (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    ((∀ t : Representative S', IsClosedPt t.point → IsFiniteTypeHom t.hom →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
          t.hom K)) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) ∧
    ((∀ t : Representative S', IsClosedPt t.point → IsFiniteTypeHom t.hom →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
          t.hom K)) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K)) :=
  have h := Equivalence.descent_dbCoh_closedFibres f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK hK' h₁ h₂
  ⟨h false, h true⟩

/-- **Proposition 10.12**, by `DCAG.Equivalence.ascent_dbCoh_quasiAffine`. -/
theorem prop_ascending (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
    {T : AlgebraicSpaces B S hS} (t : T ⟶ S') (hT : IsNoetherianSpace T)
    (ht : DCAG.AlgebraicSpace.IsQuasiAffineHom t) :
    (FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
        FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t
          K)) ∧
    (IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K) →
        IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂ t
          K)) :=
  have h := Equivalence.ascent_dbCoh_quasiAffine f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ ht K hK hK'
    h₁ h₂
  ⟨h false, h true⟩

/-- **Theorem 10.13**, by `DCAG.Equivalence.tfae_descentAscent`. -/
theorem thm_descent_ascent (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : D B S hS (Limits.pullback f₁ f₂))
    (hK : Dqc _ K) (hK' : DCAG.AlgebraicSpace.IsPseudoCoherent _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K) :
    List.TFAE
      [FullyFaithfulOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          DCAG.AlgebraicSpace.IsQuasiAffineHom t → FullyFaithfulOn (DbCoh _) (DbCoh _)
            (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          FullyFaithfulOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] ∧
    List.TFAE
      [IsEquivalenceOn (DbCoh _) (DbCoh _) (transformOver f₁ f₂ K),
        ∀ (T : AlgebraicSpaces B S hS) (t : T ⟶ S'), IsNoetherianSpace T →
          DCAG.AlgebraicSpace.IsQuasiAffineHom t → IsEquivalenceOn (DbCoh _) (DbCoh _)
            (DCAG.IntegralTransform.fibreTransform f₁ f₂ t K),
        ∀ x : Representative S', IsClosedPt x.point → IsFiniteTypeHom x.hom →
          IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K),
        ∀ p : Pts S', IsClosedPt p → ∃ x : Representative S', x.Represents p ∧
          IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform f₁ f₂
            x.hom K)] :=
  have h := Equivalence.tfae_descentAscent f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ K hK hK' h₁ h₂
  ⟨h false, h true⟩

end Descent

end GL26
