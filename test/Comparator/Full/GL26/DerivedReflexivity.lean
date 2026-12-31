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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Invertible
import TopicsForDerivedCategoriesInGeometry.Reflexivity.EtaleLocalCriterion
import TopicsForDerivedCategoriesInGeometry.Reflexivity.InvolutionInternalHom
import TopicsForDerivedCategoriesInGeometry.Reflexivity.RelativeDualizingBounded
import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.InternalHomIndependence

/-!
# Derived reflexivity: the solution of the comparator for [GL26]

The statements of `preprints/Full/GL26.lean` on derived reflexive complexes (Section 8), proved from
the library's tagged theorems.  This is a part of the solution module
`Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.Duality DCAG.Reflexivity
  DCAG.RelativelyPerfect
open DCAG.IntegralTransform (structureQcObj)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 8.2**, by `DCAG.Reflexivity.reflexMap_eq_homEquiv`. -/
theorem remark_8_2 {X : AlgebraicSpaces B S hS} (E A : D B S hS X) :
    reflexMap E A = (tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A
      ((((tensorBraiding X).app E).app (sheafHomObj E A)).hom ≫
        ((tensorSheafHomAdj E).homEquiv (sheafHomObj E A) A).symm (𝟙 _)) :=
  reflexMap_eq_homEquiv E A

/-- **Lemma 8.3**, the equivalences, by
`DCAG.Reflexivity.tfae_isDerivedReflexive_nonempty_iso_pull`. -/
theorem lem_derived_reflexive_by_covers {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (E A : D B S hS X) (hE : DbCoh X E) (hA : DbCoh X A) (hE' : IsBoundedPseudoCoherent E)
    (hEA : IsBoundedPseudoCoherent (sheafHomObj E A)) :
    List.TFAE
      [IsDerivedReflexive E A,
        Nonempty (E ≅ sheafHomObj (sheafHomObj E A) A),
        ∀ (Y : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS Y ⟶ X),
          IsQuasiCompact B S hS s.hom → IsQuasiSeparated B S hS s.hom → IsEtale B S hS s.hom →
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A),
        ∃ (Y : BigFppfOver B S hS) (s : AlgebraicGeometry.yonedaSpace B S hS Y ⟶ X),
          IsEtale B S hS s.hom ∧ IsFinitePresentation B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            IsDerivedReflexive ((pull s).obj E) ((pull s).obj A)] := by
  have h := Reflexivity.tfae_isDerivedReflexive_nonempty_iso_pull hX hE hA hE' hEA
  tfae_have 1 ↔ 2 := h.out 1 2
  have h₁₃ := h.out 1 3 rfl rfl
  tfae_have 1 → 3 := fun h' Y s hqc hqs hs ↦ h₁₃.1 h' Y s hs hqc hqs
  tfae_have 3 → 4 := fun h' ↦ by
    obtain ⟨Y, s, hfp, hs, hs'⟩ :=
      exists_isFinitePresentation_isEtale_isSurjective_chart X hX.1 hX.2.1
    exact ⟨Y, s, hs, hfp, hs', h' Y s hfp.2.1 hfp.2.2 hs⟩
  have h₁₄ := h.out 1 4 rfl rfl
  tfae_have 4 → 1 := fun ⟨Y, s, hs, _, hs', h'⟩ ↦ h₁₄.2 ⟨Y, s, hs, hs', h'⟩
  tfae_finish

/-- **Lemma 8.3**, the last sentence, by
`DCAG.Reflexivity.isDerivedReflexive_iff_of_iso`. -/
theorem lem_derived_reflexive_by_covers_of_iso
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (E A A' : D B S hS X) (_hE : DbCoh X E) (hA : DbCoh X A) (_hE' : IsBoundedPseudoCoherent E)
    (_hEA : IsBoundedPseudoCoherent (sheafHomObj E A)) (e : A ≅ A') :
    IsDerivedReflexive E A ↔ IsDerivedReflexive E A' :=
  Reflexivity.isDerivedReflexive_iff_of_iso hX hA e

/-- **Example 8.4**, by `DCAG.Reflexivity.dbCoh_upperShriek_structureQcObj_of_isFlatHom`.
-/
theorem ex_relative_dualizing_is_bounded {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (hf' : IsFlatHom f) (c : DCAG.Duality.Compactification f) :
    DbCoh Y ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)).obj :=
  dbCoh_upperShriek_structureQcObj_of_isFlatHom hY hX hf hf' c

/-- **Lemma 8.5**, by
`DCAG.Reflexivity.isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect`, for the
right adjoints given by a coherator, and
`DCAG.RelativelyQuasiPerfect.exists_qcReflexMapOfAdj_comp_eq`. -/
theorem lem_involution_for_f_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (c : DCAG.Duality.Compactification f) (E : (Dqc Y).FullSubcategory)
    (hE : DCAG.RelativelyPerfect.IsRelativelyPerfect f E.obj)
    (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H H' : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (adjH : tensorQcRight (H.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))) ⊣ H') :
    IsIso (qcReflexMapOfAdj adjE ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)) adjH) ∧
      IsDerivedReflexive E.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)).obj := by
  let adj := coheratorAdj Y hY.1 hY.2.1
  obtain ⟨h, h'⟩ := DCAG.Reflexivity.isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect
    hY hX hf c adj hE hE'
  obtain ⟨e, he⟩ := DCAG.RelativelyQuasiPerfect.exists_qcReflexMapOfAdj_comp_eq
    (tensorQcRightQcHomAdj adj E) adjE (tensorQcRightQcHomAdj adj _) adjH
  refine ⟨?_, h'⟩
  rw [← he]
  exact IsIso.comp_isIso' h inferInstance

/-- **Remark 5.17**, by the first claim of Lemma 8.5. -/
theorem remark_5_17 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (c : DCAG.Duality.Compactification f) (E : (Dqc Y).FullSubcategory)
    (hE : DCAG.RelativelyPerfect.IsRelativelyPerfect f E.obj)
    (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H H' : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (adjH : tensorQcRight (H.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))) ⊣ H') :
    IsIso (qcReflexMapOfAdj adjE ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))
      adjH) :=
  (lem_involution_for_f_perfect f hX hY hf c E hE hE' adjE adjH).1

end GL26
