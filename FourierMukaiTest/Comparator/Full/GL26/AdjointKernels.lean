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
import FourierMukai.BaseChange.Adjoints.AdjointKernel
import FourierMukai.BaseChange.Adjoints.BetaBaseChangeMap
import FourierMukai.BaseChange.Adjoints.RelativeDualizingBaseChange
import FourierMukai.BaseChange.Adjoints.UpperShriekBaseChange
import FourierMukai.BaseChange.BoundedCoherent.Preservation

/-!
# Base change for adjoints: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on the kernels of the adjoints and their base change
(Section 9), proved from the library's tagged theorems.  This is a part of the solution module
`FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.IntegralTransform
  FourierMukai.RelativelyPerfect
open FourierMukai.IntegralTransform (structureQcObj)

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open FourierMukai.BaseChange in
/-- **Lemma 9.1**, by
`isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper` of
`FourierMukai.BaseChange`. -/
theorem lem_base_change_relative_formula {X Y X' Y' : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hX' : IsNoetherianSpace X')
    (_hY' : IsNoetherianSpace Y') (hf : IsProperHom f)
    (hf' : IsFinitePresentation B S hS f.hom) (hfl : IsFlatHom f)
    (hT : TorIndependent Y.2 X'.2 X.2 f.hom g.hom)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hY.1 hY.2.1 hX.2.1
      hX'.1 hX'.2.1
      hT).app E) :=
  isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_isProper
    sq hX hX' hf hfl hf' E

open FourierMukai.BaseChange in
/-- **Lemma 9.2**, by
`FourierMukai.BaseChange.isIso_relativeDualBaseChange_of_isFlat` and
`betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap` of
`FourierMukai.BaseChange`. -/
theorem lem_base_change_relative_dualizing_complex {X Y X' Y' : AlgebraicSpaces B S hS}
    {f : Y ⟶ X} {g : X' ⟶ X} {f' : Y' ⟶ X'} {g' : Y' ⟶ Y} (sq : IsPullback g' f' f g)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hX' : IsNoetherianSpace X')
    (hY' : IsNoetherianSpace Y') (hf : IsProperHom f) (hfl : IsFlatHom f)
    (hg : FourierMukai.AlgebraicSpace.IsQuasiAffineHom g)
    (hT : TorIndependent Y.2 X'.2 X.2 f.hom g.hom)
    (hfq : IsQcqsHom f) (hfq' : IsQcqsHom f')
    {Q : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adj : (Dqc Y).ι ⊣ Q)
    {Q' : D B S hS Y' ⥤ (Dqc Y').FullSubcategory} (adj' : (Dqc Y').ι ⊣ Q')
    (E : (Dqc Y).FullSubcategory)
    (hE : DbCoh Y E.obj) (hE' : FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E.obj) :
    IsIso (qcHomPullbackMap g' adj adj' E ((upperTimes f hfq).obj (structureQcObj X)) ≫
      (qcHom adj' ((pullQc g').obj E)).map
        ((quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal sq hY.1 hY.2.1 hX.2.1
          hX'.1 hX'.2.1
            hT).app (structureQcObj X) ≫
          (upperTimes f' hfq').map (X := (pullQc g).obj (structureQcObj X)) (Y := structureQcObj X')
            (ObjectProperty.homMk (Elliptic.pullStructureIso g).hom))) := by
  let Y₀ : Mates.Sp B S hS := BaseChange.spOfNoetherian hY
  let X₀ : Mates.Sp B S hS := BaseChange.spOfNoetherian hX
  let X₀' : Mates.Sp B S hS := BaseChange.spOfNoetherian hX'
  let Y₀' : Mates.Sp B S hS := BaseChange.spOfNoetherian hY'
  have h := BaseChange.isIso_relativeDualBaseChange_of_isFlat
    (f := (ObjectProperty.homMk f : Y₀ ⟶ X₀)) (g := (ObjectProperty.homMk g : X₀' ⟶ X₀))
    (f' := (ObjectProperty.homMk f' : Y₀' ⟶ X₀')) (g' := (ObjectProperty.homMk g' : Y₀' ⟶ Y₀))
    sq adj adj' hX hY hf hfl hg E hE hE'
  rw [BaseChange.relativeDualBaseChange_eq,
    betaStructure_eq_quasicoherentDerivedRightAdjointBaseChangeMap _ _ hT] at h
  exact h

section Adjoints

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- **Proposition 9.3** (1), by
`FourierMukai.BaseChange.exists_adjunction_rightAdjointKernel`. -/
theorem prop_right_adjoint_pullback1 (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj) (hp₁ : IsQcqsHom (pullback.fst f₁ f₂))
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q) :
    Nonempty (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
        hp₂.qc hp₂.qs K ⊣
      BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁.qc hp₁.qs
        (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K)) ∧
      DbCoh _ (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K).obj :=
  have h := BaseChange.exists_adjunction_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ K hK hK₂
    hp₂ adj
  ⟨h.1 _ _ (Iso.refl _) (Iso.refl _), h.2⟩

/-- **Proposition 9.3** (2), by
`FourierMukai.BaseChange.rightAdjointKernel_baseChange`. -/
theorem prop_right_adjoint_pullback2 {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hT : IsNoetherianSpace T) (ht : FourierMukai.AlgebraicSpace.IsQuasiAffineHom t)
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj) (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q)
    (hq₁ : IsQcqsHom (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)))
    (hq₂ : IsQcqsHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)))
    {QT : D B S hS (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
      (Dqc (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
    (adjT : (Dqc (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT) :
    Nonempty ((pullQc (cubeMap f₁ f₂ t)).obj
        (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K) ≅
      BaseChange.rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₂ adjT
        ((pullQc (cubeMap f₁ f₂ t)).obj K)) ∧
      DbCoh _ (BaseChange.rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₂
        adjT ((pullQc (cubeMap f₁ f₂ t)).obj K)).obj ∧
      Nonempty (BaseChange.transform (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂.qc hq₂.qs
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⊣
        BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁.qc hq₁.qs
          (BaseChange.rightAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₂ adjT
            ((pullQc (cubeMap f₁ f₂ t)).obj K))) :=
  have h := BaseChange.rightAdjointKernel_baseChange f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ K hK
    hK₂ hp₂ adj hq₂ adjT
  ⟨h.1, h.2.1, h.2.2 _ _ (Iso.refl _) (Iso.refl _)⟩

/-- **Corollary 9.4**, by
`FourierMukai.BaseChange.exists_adjunction_dbCoh_rightAdjointKernel`,
`FourierMukai.BaseChange.dbCoh_obj_of_rightAdjointKernel` and
`FourierMukai.BaseChange.transformOver_preserves_dbCoh_of_isRelativelyPerfect`. -/
theorem cor_relatively_perfect_y2_implies_right_adjoint_restrict_to_dbcoh
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₁ : IsRelPerfOverFst f₁ f₂ K.obj) (hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q) :
    letI G := spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K).obj
    ∃ (h₁ : ∀ A : (DbCoh Y₁).FullSubcategory, DbCoh Y₂ ((transformOver f₁ f₂ K.obj).obj A.obj))
      (h₂ : ∀ A : (DbCoh Y₂).FullSubcategory, DbCoh Y₁ (G.obj A.obj)),
      Nonempty ((DbCoh Y₂).lift ((DbCoh Y₁).ι ⋙ transformOver f₁ f₂ K.obj) h₁ ⊣
        (DbCoh Y₁).lift ((DbCoh Y₂).ι ⋙ G) h₂) :=
  have hp₁ := BaseChange.isQcqsHom_fst f₁ f₂
    (BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (BaseChange.isNoetherianSpace_of_isProperHom (pullback.fst f₁ f₂)
      (BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁) (BaseChange.isProperHom_fst hf₂))
        hf₂
  ⟨fun A ↦ BaseChange.transformOver_preserves_dbCoh_of_isRelativelyPerfect f₁ f₂ hS' hf₁ hf₂
      K.property hK hK₁ A.obj A.property,
    fun A ↦ BaseChange.dbCoh_obj_of_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ K hK hK₂ hp₂ adj
      (BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁.qc hp₁.qs
        (BaseChange.rightAdjointKernel f₁ f₂ hp₂ adj K)) (Iso.refl _)
      ⟨A.obj, BaseChange.dbCoh_le_dqc _ A.property⟩ A.property,
    BaseChange.exists_adjunction_dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ K hK hK₂ hp₂
      adj _ _ (Iso.refl _) (Iso.refl _)⟩

/-- **Lemma 9.5**, by `FourierMukai.BaseChange.exists_adjunction_leftAdjointKernel`. -/
theorem lem_left_adjoint (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₁ : IsRelPerfOverFst f₁ f₂ K.obj) (hp₁ : IsQcqsHom (pullback.fst f₁ f₂))
    (hp₂ : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q) :
    Nonempty (BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        hp₁.qc hp₁.qs (BaseChange.leftAdjointKernel f₁ f₂ hp₁ adj K) ⊣
      BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂.qc hp₂.qs K) ∧
      DbCoh _ (BaseChange.leftAdjointKernel f₁ f₂ hp₁ adj K).obj :=
  have h := BaseChange.exists_adjunction_leftAdjointKernel f₁ f₂ hS' hf₁ hf₂ K hK hK₁
    hp₁ adj
  ⟨h.1 _ _ (Iso.refl _) (Iso.refl _), h.2⟩

/-- **Proposition 9.6**, by `FourierMukai.BaseChange.leftAdjointKernel_baseChange`. -/
theorem prop_left_adjoint_pullback {T : AlgebraicSpaces B S hS} (t : T ⟶ S')
    (hT : IsNoetherianSpace T) (ht : FourierMukai.AlgebraicSpace.IsQuasiAffineHom t)
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁)
    (_hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (hK : FourierMukai.AlgebraicSpace.IsPseudoCoherent _ K.obj)
    (hK₁ : IsRelPerfOverFst f₁ f₂ K.obj) (hp₁ : IsQcqsHom (pullback.fst f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q)
    (hq₁ : IsQcqsHom (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)))
    (hq₂ : IsQcqsHom (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)))
    {QT : D B S hS (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t)) ⥤
      (Dqc (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).FullSubcategory}
    (adjT : (Dqc (Limits.pullback (pullback.snd f₁ t) (pullback.snd f₂ t))).ι ⊣ QT) :
    Nonempty ((pullQc (cubeMap f₁ f₂ t)).obj
        (BaseChange.leftAdjointKernel f₁ f₂ hp₁ adj K) ≅
      BaseChange.leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₁ adjT
        ((pullQc (cubeMap f₁ f₂ t)).obj K)) ∧
      DbCoh _ (BaseChange.leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₁
        adjT ((pullQc (cubeMap f₁ f₂ t)).obj K)).obj ∧
      Nonempty (BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁.qc hq₁.qs
          (BaseChange.leftAdjointKernel (pullback.snd f₁ t) (pullback.snd f₂ t) hq₁ adjT
            ((pullQc (cubeMap f₁ f₂ t)).obj K)) ⊣
        BaseChange.transform (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂.qc hq₂.qs
          ((pullQc (cubeMap f₁ f₂ t)).obj K)) :=
  have h := BaseChange.leftAdjointKernel_baseChange f₁ f₂ t hS' hT ht hf₁ hf₂ hfl₂ K hK
    hK₁ hp₁ adj hq₁ adjT
  ⟨h.1, h.2.1, h.2.2 _ _ (Iso.refl _) (Iso.refl _)⟩

end Adjoints

end GL26
