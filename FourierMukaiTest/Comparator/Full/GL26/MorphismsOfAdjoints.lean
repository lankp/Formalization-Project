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
import FourierMukai.BaseChange.CubeMates
import FourierMukai.Equivalence.Cube
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Mates

/-!
# Integral transforms as morphisms of adjoints: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on the base change morphisms of integral transforms and
their mates (Lemmas 10.1 and 10.2 to Remark 10.7), proved from the library's theorems.  This is a
part of the solution module `FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.Duality FourierMukai.IntegralTransform
  FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Cube

variable {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (t : T ⟶ S')

/-- **Lemma 10.1**, by
`FourierMukai.BaseChange.exists_iso_app_eq_transformPushMap`. -/
theorem lem_fm_cube_pullback_natural_isomorphism (hfl : IsFlatHom (pullback.fst f₁ f₂))
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (ht₁ : IsQuasiCompact B S hS (pullback.fst f₁ t).hom)
    (ht₁' : IsQuasiSeparated B S hS (pullback.fst f₁ t).hom)
    (ht₂ : IsQuasiCompact B S hS (pullback.fst f₂ t).hom)
    (ht₂' : IsQuasiSeparated B S hS (pullback.fst f₂ t).hom)
    (hc : IsQuasiCompact B S hS (cubeMap f₁ f₂ t).hom)
    (hc' : IsQuasiSeparated B S hS (cubeMap f₁ f₂ t).hom)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory) :
    ∃ β : pushQc (pullback.fst f₁ t) ht₁ ht₁' ⋙
        BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ≅
      BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⋙
        pushQc (pullback.fst f₂ t) ht₂ ht₂',
      ∀ E, (β.hom.app E).hom =
        BaseChange.transformPushMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj :=
  BaseChange.exists_iso_app_eq_transformPushMap (Equivalence.setupCube f₁ f₂ t) K hfl
    ht₁ ht₁' ht₂ ht₂' hc hc'

/-- **Lemma 10.2**, by
`FourierMukai.BaseChange.mateEquiv_eq_of_app_eq`. -/
theorem lem_integral_transform_is_morphism_of_adjoints
    (_hS' : IsNoetherianSpace S') (_hT : IsNoetherianSpace T)
    (_hf₁ : IsProperHom f₁) (_hfl₁ : IsFlatHom f₁) (_hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (ht₁ : IsQuasiCompact B S hS (pullback.fst f₁ t).hom)
    (ht₁' : IsQuasiSeparated B S hS (pullback.fst f₁ t).hom)
    (ht₂ : IsQuasiCompact B S hS (pullback.fst f₂ t).hom)
    (ht₂' : IsQuasiSeparated B S hS (pullback.fst f₂ t).hom)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (α : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⋙
        pullQc (pullback.fst f₂ t) ≅
      pullQc (pullback.fst f₁ t) ⋙ BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K))
    (hα : ∀ E, (α.hom.app E).hom =
        BaseChange.transformPullMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj)
    (β : pushQc (pullback.fst f₁ t) ht₁ ht₁' ⋙
        BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ≅
      BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⋙
        pushQc (pullback.fst f₂ t) ht₂ ht₂')
    (hβ : ∀ E, (β.hom.app E).hom =
        BaseChange.transformPushMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj)
    (adj₁ : pullQc (pullback.fst f₁ t) ⊣ pushQc (pullback.fst f₁ t) ht₁ ht₁')
    (hadj₁ : ∀ E, (adj₁.counit.app E).hom = (pullPushAdj (pullback.fst f₁ t)).counit.app E.obj)
    (adj₂ : pullQc (pullback.fst f₂ t) ⊣ pushQc (pullback.fst f₂ t) ht₂ ht₂')
    (hadj₂ : ∀ E, (adj₂.counit.app E).hom = (pullPushAdj (pullback.fst f₂ t)).counit.app E.obj) :
    mateEquiv adj₁ adj₂ α.hom = β.hom ∧ (mateEquiv adj₁ adj₂).symm β.hom = α.hom :=
  have h := BaseChange.mateEquiv_eq_of_app_eq (Equivalence.setupCube f₁ f₂ t) K hα hβ
    adj₁ hadj₁ adj₂ hadj₂
  ⟨h, (Equiv.symm_apply_eq _).2 h.symm⟩

/-- **Remark 10.4**, by Lemma 10.2 and the
unit square of a pair of mates. -/
theorem remark_10_4 (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (ht₁ : IsQuasiCompact B S hS (pullback.fst f₁ t).hom)
    (ht₁' : IsQuasiSeparated B S hS (pullback.fst f₁ t).hom)
    (ht₂ : IsQuasiCompact B S hS (pullback.fst f₂ t).hom)
    (ht₂' : IsQuasiSeparated B S hS (pullback.fst f₂ t).hom)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (α : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⋙
        pullQc (pullback.fst f₂ t) ≅
      pullQc (pullback.fst f₁ t) ⋙ BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K))
    (hα : ∀ E, (α.hom.app E).hom =
        BaseChange.transformPullMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj)
    (β : pushQc (pullback.fst f₁ t) ht₁ ht₁' ⋙
        BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ≅
      BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⋙
        pushQc (pullback.fst f₂ t) ht₂ ht₂')
    (hβ : ∀ E, (β.hom.app E).hom =
        BaseChange.transformPushMap (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
          K.obj E.obj)
    (adj₁ : pullQc (pullback.fst f₁ t) ⊣ pushQc (pullback.fst f₁ t) ht₁ ht₁')
    (hadj₁ : ∀ E, (adj₁.counit.app E).hom = (pullPushAdj (pullback.fst f₁ t)).counit.app E.obj)
    (adj₂ : pullQc (pullback.fst f₂ t) ⊣ pushQc (pullback.fst f₂ t) ht₂ ht₂')
    (hadj₂ : ∀ E, (adj₂.counit.app E).hom = (pullPushAdj (pullback.fst f₂ t)).counit.app E.obj)
    (E : (Dqc Y₁).FullSubcategory) :
    adj₂.unit.app ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
          hp₂ hp₂' K).obj E) ≫
        (pushQc (pullback.fst f₂ t) ht₂ ht₂').map (α.hom.app E) =
      (BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K).map
          (adj₁.unit.app E) ≫
        β.hom.app ((pullQc (pullback.fst f₁ t)).obj E) := by
  rw [← (lem_integral_transform_is_morphism_of_adjoints f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ hp₂ hp₂'
    hq₂ hq₂' ht₁ ht₁' ht₂ ht₂' K α hα β hβ adj₁ hadj₁ adj₂ hadj₂).1]
  exact (unit_mateEquiv adj₁ adj₂ α.hom E).symm

/-- **Proposition 10.5**, by
`FourierMukai.BaseChange.isIso_mateEquiv_symm_of_app_eq` for the cube with `Y₁` and `Y₂`
exchanged. -/
theorem prop_pullbacks_is_a_morphism_of_adjoint_integral_transforms
    (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
    (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (_ht : FourierMukai.AlgebraicSpace.IsQuasiAffineHom t)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (_hK : DbCoh _ K.obj) (_hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q)
    (hp₁ : IsQuasiCompact B S hS (pullback.fst f₁ f₂).hom)
    (hp₁' : IsQuasiSeparated B S hS (pullback.fst f₁ f₂).hom)
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₁ : IsQuasiCompact B S hS (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₁' : IsQuasiSeparated B S hS (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (α : BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K) ⋙
        pullQc (pullback.fst f₁ t) ≅
      pullQc (pullback.fst f₂ t) ⋙
        BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj (BaseChange.rightAdjointKernel f₁ f₂ hp adj K)))
    (hα : ∀ A, (α.hom.app A).hom =
      BaseChange.transformPullMap (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K).obj A.obj)
    (adjK : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⊣
      BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))
    (adjT : BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⊣
      BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))) :
    IsIso ((mateEquiv adjK adjT).symm α.hom) :=
  have hC := Equivalence.pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂
  BaseChange.isIso_mateEquiv_symm_of_app_eq
    (Equivalence.swapCube (Equivalence.setupCube f₁ f₂ t)) _
    (Equivalence.isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) hC.qc_t₂ hC.qs_t₂ hC.qc_t₁ hC.qs_t₁
    (Equivalence.isQuasiCompact_setupCube_t' f₁ f₂ t hS' hT hf₁ hf₂)
    (Equivalence.isQuasiSeparated_setupCube_t' f₁ f₂ t hT hf₁ hf₂) hα adjK adjT

/-- **Remark 10.7**, by
`CategoryTheory.Adjunction.mateUnitCounitSquares`. -/
theorem rem_ff_descent (_hS' : IsNoetherianSpace S') (_hT : IsNoetherianSpace T)
    (_hf₁ : IsProperHom f₁) (_hfl₁ : IsFlatHom f₁) (_hf₂ : IsProperHom f₂) (_hfl₂ : IsFlatHom f₂)
    (_ht : FourierMukai.AlgebraicSpace.IsQuasiAffineHom t)
    (K : (Dqc (Limits.pullback f₁ f₂)).FullSubcategory)
    (_hK : DbCoh _ K.obj) (_hK₂ : IsRelPerfOverSnd f₁ f₂ K.obj)
    (hp : IsQcqsHom (pullback.snd f₁ f₂))
    {Q : D B S hS (Limits.pullback f₁ f₂) ⥤ (Dqc (Limits.pullback f₁ f₂)).FullSubcategory}
    (adj : (Dqc (Limits.pullback f₁ f₂)).ι ⊣ Q)
    (hp₁ : IsQuasiCompact B S hS (pullback.fst f₁ f₂).hom)
    (hp₁' : IsQuasiSeparated B S hS (pullback.fst f₁ f₂).hom)
    (hp₂ : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
    (hp₂' : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
    (hq₂ : IsQuasiCompact B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₂' : IsQuasiSeparated B S hS (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₁ : IsQuasiCompact B S hS (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (hq₁' : IsQuasiSeparated B S hS (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)).hom)
    (α : BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K) ⋙
        pullQc (pullback.fst f₁ t) ≅
      pullQc (pullback.fst f₂ t) ⋙
        BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj (BaseChange.rightAdjointKernel f₁ f₂ hp adj K)))
    (_hα : ∀ A, (α.hom.app A).hom =
      BaseChange.transformPullMap (pullback.lift_snd _ _ _) (pullback.lift_fst _ _ _)
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K).obj A.obj)
    (adjK : BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) hp₂ hp₂' K ⊣
      BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))
    (adjT : BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K) ⊣
      BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))) :
    (∀ E : (Dqc Y₁).FullSubcategory,
      adjT.unit.app ((pullQc (pullback.fst f₁ t)).obj E) ≫
          (BaseChange.transform (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₁ hq₁'
          ((pullQc (cubeMap f₁ f₂ t)).obj
            (BaseChange.rightAdjointKernel f₁ f₂ hp adj K))).map
            (((mateEquiv adjK adjT).symm α.hom).app E) =
        (pullQc (pullback.fst f₁ t)).map (adjK.unit.app E) ≫
          α.hom.app ((BaseChange.transform (pullback.fst f₁ f₂) (pullback.snd f₁ f₂)
            hp₂ hp₂' K).obj E)) ∧
      ∀ A : (Dqc Y₂).FullSubcategory,
        ((mateEquiv adjK adjT).symm α.hom).app
            ((BaseChange.transform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) hp₁ hp₁'
        (BaseChange.rightAdjointKernel f₁ f₂ hp adj K)).obj A) ≫
            (pullQc (pullback.fst f₂ t)).map (adjK.counit.app A) =
          (BaseChange.transform
          (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hq₂ hq₂'
          ((pullQc (cubeMap f₁ f₂ t)).obj K)).map
              (α.hom.app A) ≫
            adjT.counit.app ((pullQc (pullback.fst f₂ t)).obj A) :=
  have h := Adjunction.mateUnitCounitSquares adjK adjT α.hom
  ⟨fun E ↦ (h.unit_comp E).symm, fun A ↦ (h.counit_comp A).symm⟩

end Cube

end GL26
