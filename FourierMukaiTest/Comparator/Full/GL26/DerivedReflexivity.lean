/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DerivedCategory.Triangulated.Defs
import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
import FourierMukai.AlgebraicSpace.InternalHom.Defs
import FourierMukai.BaseChange.Adjoints.Defs
import FourierMukai.BaseChange.Cube.Defs
import FourierMukai.BaseChange.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.Duality.Defs
import FourierMukai.Examples.Defs
import FourierMukai.Examples.EllipticFibration.Defs
import FourierMukai.IntegralTransform.Defs
import FourierMukai.IntegralTransform.Kernels.Defs
import FourierMukai.IntegralTransform.Kernels.Induced.Defs
import FourierMukai.Mates.Defs
import FourierMukai.Mates.Monoidal.Defs
import FourierMukai.Mates.PullPush.Defs
import FourierMukai.Openness.Defs
import FourierMukai.Perfectness.Defs
import FourierMukai.Reflexivity.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.WeakApproximability.Defs
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafDuality
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleHigherDirectImageRestriction
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Basic
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Perfect.SupportedClassicalGenerator
import StacksFrontier.AlgebraicGeometry.Properties.Regular
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineDirectImageFree
import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjoint
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSubmodulePushforward
import StacksFrontier.AlgebraicGeometry.Spaces.FieldExtensionDescent.AlgebraicClosureSite
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompactImageFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InverseImageSliceTensor
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RelativeSubcategory
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedQuasicoherentDerived
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeAmpleOpenLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct
import FourierMukai.AlgebraicSpace.Invertible
import FourierMukai.Reflexivity.EtaleLocalCriterion
import FourierMukai.Reflexivity.InvolutionInternalHom
import FourierMukai.Reflexivity.RelativeDualizingBounded
import FourierMukai.RelativelyQuasiPerfect.InternalHomIndependence

/-!
# Derived reflexivity: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on derived reflexive complexes (Section 8), proved from
the library's tagged theorems.  This is a part of the solution module
`FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.Reflexivity
  FourierMukai.RelativelyPerfect
open FourierMukai.IntegralTransform (structureQcObj)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 8.2**, by `FourierMukai.Reflexivity.reflexMap_eq_homEquiv`. -/
theorem remark_8_2 {X : AlgebraicSpaces B S hS} (E A : D B S hS X) :
    reflexMap E A = (tensorSheafHomAdj (sheafHomObj E A)).homEquiv E A
      ((((tensorBraiding X).app E).app (sheafHomObj E A)).hom ≫
        ((tensorSheafHomAdj E).homEquiv (sheafHomObj E A) A).symm (𝟙 _)) :=
  reflexMap_eq_homEquiv E A

/-- **Lemma 8.3**, the equivalences, by
`FourierMukai.Reflexivity.tfae_isDerivedReflexive_nonempty_iso_pull`. -/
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
`FourierMukai.Reflexivity.isDerivedReflexive_iff_of_iso`. -/
theorem lem_derived_reflexive_by_covers_of_iso
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (E A A' : D B S hS X) (_hE : DbCoh X E) (hA : DbCoh X A) (_hE' : IsBoundedPseudoCoherent E)
    (_hEA : IsBoundedPseudoCoherent (sheafHomObj E A)) (e : A ≅ A') :
    IsDerivedReflexive E A ↔ IsDerivedReflexive E A' :=
  Reflexivity.isDerivedReflexive_iff_of_iso hX hA e

/-- **Example 8.4**, by `FourierMukai.Reflexivity.dbCoh_upperShriek_structureQcObj_of_isFlatHom`.
-/
theorem ex_relative_dualizing_is_bounded {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (hf' : IsFlatHom f) (c : FourierMukai.Duality.Compactification f) :
    DbCoh Y ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)).obj :=
  dbCoh_upperShriek_structureQcObj_of_isFlatHom hY hX hf hf' c

/-- **Lemma 8.5**, by
`FourierMukai.Reflexivity.isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect`, for the
right adjoints given by a coherator, and
`FourierMukai.RelativelyQuasiPerfect.exists_qcReflexMapOfAdj_comp_eq`. -/
theorem lem_involution_for_f_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (c : FourierMukai.Duality.Compactification f) (E : (Dqc Y).FullSubcategory)
    (hE : FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E.obj)
    (hE' : FourierMukai.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H H' : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (adjH : tensorQcRight (H.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))) ⊣ H') :
    IsIso (qcReflexMapOfAdj adjE ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)) adjH) ∧
      IsDerivedReflexive E.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X)).obj := by
  let adj := coheratorAdj Y hY.1 hY.2.1
  obtain ⟨h, h'⟩ := FourierMukai.Reflexivity.isIso_qcReflexMap_upperShriek_of_isRelativelyPerfect
    hY hX hf c adj hE hE'
  obtain ⟨e, he⟩ := FourierMukai.RelativelyQuasiPerfect.exists_qcReflexMapOfAdj_comp_eq
    (tensorQcRightQcHomAdj adj E) adjE (tensorQcRightQcHomAdj adj _) adjH
  refine ⟨?_, h'⟩
  rw [← he]
  exact IsIso.comp_isIso' h inferInstance

/-- **Remark 5.17**, by the first claim of Lemma 8.5. -/
theorem remark_5_17 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsProperHom f)
    (c : FourierMukai.Duality.Compactification f) (E : (Dqc Y).FullSubcategory)
    (hE : FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E.obj)
    (hE' : FourierMukai.AlgebraicSpace.IsPseudoCoherent Y E.obj)
    {H H' : (Dqc Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory} (adjE : tensorQcRight E ⊣ H)
    (adjH : tensorQcRight (H.obj ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))) ⊣ H') :
    IsIso (qcReflexMapOfAdj adjE ((upperShriek c hX.1 hX.2.1).obj (structureQcObj X))
      adjH) :=
  (lem_involution_for_f_perfect f hX hY hf c E hE hE' adjE adjH).1

end GL26
