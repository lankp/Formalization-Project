/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.AdjointKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.ProperProjections
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.AdjointBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Cube
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced

/-!
# Base change of the unit and the counit of adjoint integral transforms

Let `E` be a kernel on `Y₁ ×_{S'} Y₂` and `E_R` the kernel of the right adjoint of `Φ_E`.  After a
quasi-affine base change `t : T ⟶ S'`, the transforms with kernels `E_T` and `(E_R)_T` are again
adjoint, and the cone of the unit `η'_{Lt₁^*A}` is perfect if and only if `Lt₁^*` of the cone of
`η_A` is; the same holds for the counits.

## Main results

* `DCAG.SingularityCategory.exists_adjunction_trW_unit_app_iff`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Section 5.
* [GL26, Propositions 9.3 and 10.5, Remark 10.7].

## Tags

integral transform, base change, adjunction, unit, perfect complex
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.RelativelyPerfect
open DCAG.BaseChange (qcTransform qcSymmTransform properRightAdjointKernel)
open DCAG.Equivalence

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (t : T ⟶ S') (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
  (ht : AlgebraicSpace.IsQuasiAffineHom t) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂)
  (hfl₂ : IsFlatHom f₂)

include hfl₁ ht in
/-- Let `f₁`, `f₂` be proper, `f₁` flat, `S'` and `T` Noetherian, `t : T ⟶ S'` quasi-affine, and let
`E` be pseudo-coherent and relatively perfect over `Y₂`, with kernel `E_R` of the right adjoint of
`Φ_E`.  The transforms with kernels `E_T` and `(E_R)_T` are adjoint on `D_qc` ([GL26, Proposition
10.5]). -/
theorem nonempty_adjunction_PhiTQc_baseChange
    (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : AlgebraicSpace.IsPseudoCoherent _ E.obj)
    (h₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q) :
    Nonempty (PhiTQc (pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂) E.property ⊣
      PhiTQc (pushQcqs_swapCube_setupCube f₁ f₂ t hS' hT hf₁ hf₂)
        (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).property) := by
  have hC := pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂
  have hC' := pushQcqs_swapCube_setupCube f₁ f₂ t hS' hT hf₁ hf₂
  let K := properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E
  have hY₂T := isNoetherianSpace_of_isProperHom (pullback.snd f₂ t) hT (isProperHom_snd hf₂)
  have hWT := isNoetherianSpace_of_isProperHom
    (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) hY₂T
    (isProperHom_snd (isProperHom_snd hf₁))
  have hpT := isQcqsHom_snd (pullback.snd f₁ t) (pullback.snd f₂ t) hY₂T hWT
    (isProperHom_snd hf₁)
  obtain ⟨⟨e⟩, -, h⟩ :=
    DCAG.BaseChange.rightAdjointKernel_baseChange f₁ f₂ t hS' hT ht
      hf₁ hfl₁ hf₂ E hE h₂ _ adjZ hpT (coheratorAdj _ hWT.1 hWT.2.1)
  let eF := Functor.isoWhiskerRight (phiTQcIso hC E.property) _ ≪≫
    fibreTransformDqcIso f₁ f₂ t _ _ E
  let eG := swapPhiTQcCompιIso hC' K.property ≪≫ Functor.isoWhiskerLeft (Dqc (pullback f₂ t)).ι
    (spanTransformMapIso _ _ ((Dqc _).ι.mapIso e))
  exact h (PhiTQc hC E.property) (PhiTQc hC' K.property) eF eG

include hT ht hfl₁ hfl₂ in
/-- Let `f_i : Y_i ⟶ S'` be proper and flat, `S'` and `T` Noetherian, `t : T ⟶ S'` quasi-affine, and
let `E` be pseudo-coherent and relatively perfect over `Y₂`, with kernel `E_R` of the right adjoint.
For every adjunction `Φ_E ⊣ Φ_{E_R}` on `D_qc`, with unit `η` and counit `ε`, there is an adjunction
`Φ_{E_T} ⊣ Φ_{(E_R)_T}` on `D_qc` such that the cone of its unit at `Lt₁^*A` is perfect if and only
if `Lt₁^*` of the cone of `η_A` is, and the cone of its counit at `Lt₂^*A` is perfect if and only if
`Lt₂^*` of the cone of `ε_A` is ([GL26, Remark 10.7]). -/
theorem exists_adjunction_trW_unit_app_iff
    (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : AlgebraicSpace.IsPseudoCoherent _ E.obj)
    (h₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
    {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
    (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
    (adj : qcTransform f₁ f₂ hS' hf₁ hf₂ E ⊣
      qcSymmTransform f₁ f₂ hS' hf₁ hf₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E)) :
    ∃ (F : (Dqc (pullback f₁ t)).FullSubcategory ⥤ (Dqc (pullback f₂ t)).FullSubcategory)
      (G : (Dqc (pullback f₂ t)).FullSubcategory ⥤ (Dqc (pullback f₁ t)).FullSubcategory)
      (_ : F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ IntegralTransform.fibreTransform f₁ f₂ t E.obj)
      (_ : G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ spanTransform
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
        (IntegralTransform.baseChangeKernel f₁ f₂ t (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ
          E).obj))
      (adj' : F ⊣ G),
      (∀ A : (Dqc Y₁).FullSubcategory,
        (Perf _).trW ((pull (pullback.fst f₁ t)).map (adj.unit.app A).hom) ↔
          (Perf _).trW (adj'.unit.app ((pullQc (pullback.fst f₁ t)).obj A)).hom) ∧
      ∀ A : (Dqc Y₂).FullSubcategory,
        (Perf _).trW ((pull (pullback.fst f₂ t)).map (adj.counit.app A).hom) ↔
          (Perf _).trW (adj'.counit.app ((pullQc (pullback.fst f₂ t)).obj A)).hom := by
  have hC := pushQcqs_setupCube f₁ f₂ t hS' hT hf₁ hf₂
  have hC' := pushQcqs_swapCube_setupCube f₁ f₂ t hS' hT hf₁ hf₂
  let K := properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E
  obtain ⟨adj'⟩ := nonempty_adjunction_PhiTQc_baseChange f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ E hE h₂ adjZ
  refine ⟨PhiTQc hC E.property, PhiTQc hC' K.property,
    Functor.isoWhiskerRight (phiTQcIso hC E.property) _ ≪≫ fibreTransformDqcIso f₁ f₂ t _ _ E,
    swapPhiTQcCompιIso hC' K.property, adj', ?_⟩
  -- the squares of [GL26, Remark 10.7], whose mates are invertible
  let adj₀ : PhiQc hC E.property ⊣ PhiQc hC' K.property := adj
  have hqc := isQuasiCompact_setupCube_t' f₁ f₂ t hS' hT hf₁ hf₂
  have hqs := isQuasiSeparated_setupCube_t' f₁ f₂ t hT hf₁ hf₂
  have hα : IsIso (alphaQc hC' K.property) := (isIso_alphaQc_betaQc_and_mateEquiv_eq_of_isFlat hC'
    K.property (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂) (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) hqc hqs).1
  have hl := isIso_mateEquiv_symm_alphaQc (setupCube f₁ f₂ t) hC hC' E.property K.property
    (isFlat_setupCube_f'₁ f₁ f₂ t hfl₁) (isFlat_setupCube_f'₂ f₁ f₂ t hfl₂) hqc hqs adj₀ adj'
  refine ⟨fun A ↦ ?_, fun A ↦ ?_⟩
  · have h₁ : IsIso ((alphaQc hC' K.property).app ((PhiQc hC E.property).obj A)) :=
      NatIso.isIso_app_of_isIso _ _
    have h₂ : IsIso (((mateEquiv adj₀ adj').symm (alphaQc hC' K.property)).app A) :=
      NatIso.isIso_app_of_isIso _ _
    exact Adjunction.prop_map_unit_app_iff_of_mates adj₀ adj' (alphaQc hC' K.property)
      ((Perf (pullback f₁ t)).trW.inverseImage (Dqc _).ι) A h₁ h₂
  · refine Adjunction.prop_map_counit_app_iff_of_mates adj₀ adj' (alphaQc hC' K.property)
      ((Perf (pullback f₂ t)).trW.inverseImage (Dqc _).ι) A ?_ ?_
    · exact NatIso.isIso_app_of_isIso (alphaQc hC' K.property) A
    · exact NatIso.isIso_app_of_isIso _ _

end DCAG.SingularityCategory
