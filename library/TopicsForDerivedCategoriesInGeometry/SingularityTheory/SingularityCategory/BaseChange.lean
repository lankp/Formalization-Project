/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Adjunction.FullyFaithful
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.QuasiAffineBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.ProperProjections
public import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Bounded
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.AdjointPair
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.UnitBaseChange

/-!
# Base change of the functors on singularity categories

Let `f_i : Y_i ⟶ S'` be proper flat morphisms to a Noetherian algebraic space, and let
`E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` and the kernel `E_R = 𝐑𝓗om(E, p₂^!𝒪_{Y₂})` of the right adjoint of `Φ_E`
be relatively perfect over each `Y_i`.  This is the *adjoint situation* ([Lan26g, Setup 4.2]). Let
`t : T ⟶ S'` be a quasi-affine morphism of Noetherian algebraic spaces.  The base change `E_T`
induces a functor `Φ_{E_T}^sg` from `D_sg(Y₁ ×_{S'} T)` to `D_sg(Y₂ ×_{S'} T)`.  If the pullback of
`G₁` is a classical generator of `D^b_coh(Y₁ ×_{S'} T)`, then `Φ_{E_T}^sg` is fully faithful if and
only if the pullback of the cone of the unit `η_{G₁}` over `S'` is perfect.

## Main definitions

* `DCAG.SingularityCategory.fibreTransformSg`: the functor `Φ_{E_T}^sg`.
* `DCAG.SingularityCategory.symmFibreTransformSg`: the functor in the other direction.

## Main results

* `DCAG.SingularityCategory.full_and_faithful_fibreTransformSg_iff`,
  `…full_and_faithful_symmFibreTransformSg_iff`, `…isEquivalence_fibreTransformSg_iff`: the criteria
  on the cones of the unit and of the counit over `S'`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Section 5.
* [GL26, Corollary 6.18, Proposition 9.3, Remark 10.7].

## Tags

singularity category, integral transform, base change, fully faithful, equivalence
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (t : T ⟶ S') (hS' : IsNoetherianSpace S') (hT : IsNoetherianSpace T)
  (ht : AlgebraicSpace.IsQuasiAffineHom t) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂)
  (hfl₂ : IsFlatHom f₂)

include hS' hT ht hf₁ hf₂ hfl₂ in
/-- The base change `K_T` of a kernel `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over `Y₁`,
along a quasi-affine morphism `t : T ⟶ S'`, lies in `D^b_coh`. -/
theorem dbCoh_baseChangeKernel {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
    (h₁ : IsRelPerfOverFst f₁ f₂ K) : DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
  dbCoh_iff.2 ⟨RelativelyPerfect.dbqc_of_isRelativelyPerfect _
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h₁),
    isPseudoCoherent_smallEtaleDerivedModulePullback _ _ hK.isPseudoCoherent⟩

variable {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K) (h₁ : IsRelPerfOverFst f₁ f₂ K)
  (h₂ : IsRelPerfOverSnd f₁ f₂ K)

include hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ in
/-- `Φ_{K_T}` preserves `D^b_coh` and `Perf`. -/
theorem dbCoh_le_and_perf_le_inverseImage_fibreTransform :
    DbCoh _ ≤ (DbCoh _).inverseImage (transformOver (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      Perf _ ≤ (Perf _).inverseImage (transformOver (pullback.snd f₁ t) (pullback.snd f₂ t)
        (IntegralTransform.baseChangeKernel f₁ f₂ t K)) :=
  dbCoh_le_and_perf_le_inverseImage_transformOver (pullback.snd f₁ t) (pullback.snd f₂ t) hT
    (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    (dbCoh_baseChangeKernel f₁ f₂ t hS' hT ht hf₁ hf₂ hfl₂ hK h₁)
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h₁)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h₂)

include hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ in
/-- The integral transform with kernel `K_T` in the other direction preserves `D^b_coh` and
`Perf`. -/
theorem dbCoh_le_and_perf_le_inverseImage_symmFibreTransform :
    DbCoh _ ≤ (DbCoh _).inverseImage (spanTransform
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) ∧
      Perf _ ≤ (Perf _).inverseImage (spanTransform
        (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t))
        (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
          (IntegralTransform.baseChangeKernel f₁ f₂ t K)) :=
  dbCoh_le_and_perf_le_inverseImage_spanTransform (pullback.snd f₁ t) (pullback.snd f₂ t) hT
    (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    (dbCoh_baseChangeKernel f₁ f₂ t hS' hT ht hf₁ hf₂ hfl₂ hK h₁)
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h₁)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h₂)

/-- The functor `Φ_{K_T}^sg : D_sg(Y₁ ×_{S'} T) ⥤ D_sg(Y₂ ×_{S'} T)` of the base change `K_T` of a
kernel `K` relatively perfect over each `Y_i`, along a quasi-affine morphism `t : T ⟶ S'`. -/
def fibreTransformSg : Dsg (pullback f₁ t) ⥤ Dsg (pullback f₂ t) :=
  transformSg (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
    (isProperHom_snd hf₂) (dbCoh_baseChangeKernel f₁ f₂ t hS' hT ht hf₁ hf₂ hfl₂ hK h₁)
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h₁)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h₂)

/-- The functor `fibreTransformSg` is `Φ^sg` of the kernel pulled back to `T`. -/
theorem fibreTransformSg_eq :
    fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ = transformSg
    (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    (dbCoh_baseChangeKernel f₁ f₂ t hS' hT ht hf₁ hf₂ hfl₂ hK h₁)
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h₁)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h₂) :=
  rfl

/-- The functor `D_sg(Y₂ ×_{S'} T) ⥤ D_sg(Y₁ ×_{S'} T)` in the other direction, induced by the
integral transform with kernel `K_T`. -/
def symmFibreTransformSg : Dsg (pullback f₂ t) ⥤ Dsg (pullback f₁ t) :=
  symmTransformSg (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁)
    (isProperHom_snd hf₂) (dbCoh_baseChangeKernel f₁ f₂ t hS' hT ht hf₁ hf₂ hfl₂ hK h₁)
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h₁)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h₂)

/-- The functor `symmFibreTransformSg` is `symmTransformSg` of the kernel pulled back to `T`. -/
theorem symmFibreTransformSg_eq :
    symmFibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ = symmTransformSg
    (pullback.snd f₁ t) (pullback.snd f₂ t) hT (isProperHom_snd hf₁) (isProperHom_snd hf₂)
    (dbCoh_baseChangeKernel f₁ f₂ t hS' hT ht hf₁ hf₂ hfl₂ hK h₁)
    (isRelPerfOverFst_baseChangeKernel f₁ f₂ t hS' hT hf₁ hf₂ hfl₂ ht h₁)
    (isRelPerfOverSnd_baseChangeKernel f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ ht h₂) :=
  rfl

/-- The functor `Φ_{K_T}^sg` is induced by the transform `Φ_{K_T}`. -/
theorem isInducedOnDsg_fibreTransformSg :
    IsInducedOnDsg (IntegralTransform.fibreTransform f₁ f₂ t K)
      (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂) := by
  rw [IntegralTransform.fibreTransform_eq]
  exact isInducedOnDsg_transformSg _ _ _ _ _ _ _ _

/-- The transform `Φ_{K_T}` induces a fully faithful functor on singularity categories if and only
if `Φ_{K_T}^sg` is fully faithful. -/
theorem isFullyFaithfulOnDsg_fibreTransform_iff :
    IsFullyFaithfulOnDsg (IntegralTransform.fibreTransform f₁ f₂ t K) ↔
      (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
        (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful := by
  rw [IntegralTransform.fibreTransform_eq]
  exact isFullyFaithfulOnDsg_transformOver_iff _ _ _ _ _ _ _ _

/-- The transform `Φ_{K_T}` induces an equivalence of singularity categories if and only if
`Φ_{K_T}^sg` is an equivalence. -/
theorem isEquivalenceOnDsg_fibreTransform_iff :
    IsEquivalenceOnDsg (IntegralTransform.fibreTransform f₁ f₂ t K) ↔
      (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence := by
  rw [IntegralTransform.fibreTransform_eq]
  exact isEquivalenceOnDsg_transformOver_iff _ _ _ _ _ _ _ _

section Criterion

variable (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (hE₁ : IsRelPerfOverFst f₁ f₂ E.obj) (hE₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (adj : qcTransform f₁ f₂ hS' hf₁ hf₂ E ⊣
    qcSymmTransform f₁ f₂ hS' hf₁ hf₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E))

include hR₁ hR₂ in
/-- **The criterion on the cone of the unit after base change** ([Lan26g, Lemma 4.10])**.**  In the
adjoint situation let `t : T ⟶ S'` be quasi-affine, with `T` Noetherian, and let `G₁ ∈ D^b_coh(Y₁)`
be such that `Lt₁^*G₁` is a classical generator of `D^b_coh(Y₁ ×_{S'} T)`.  Then `Φ_{E_T}^sg` is
fully faithful if and only if `Lt₁^*` of the cone of the unit `η_{G₁}` of `Φ_E ⊣ Φ_{E_R}` is
perfect. -/
theorem full_and_faithful_fibreTransformSg_iff (G₁ : D B S hS Y₁) (hG₁ : DbCoh Y₁ G₁)
    (hG₁T : DbCoh _ ((pull (pullback.fst f₁ t)).obj G₁))
    (hgen : (ObjectProperty.singleton (⟨_, hG₁T⟩ : (DbCoh _).FullSubcategory)).triangEnvelope =
      ⊤) :
    (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).Full ∧
        (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).Faithful ↔
      (Perf _).trW ((pull (pullback.fst f₁ t)).map
        (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom) := by
  obtain ⟨F, G, eF, eG, adj', hu, -⟩ := exists_adjunction_trW_unit_app_iff f₁ f₂ t hS' hT ht hf₁
    hfl₁ hf₂ hfl₂ E hE.isPseudoCoherent hE₂ adjZ adj
  have hR := dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  have hR' := dbCoh_le_and_perf_le_inverseImage_symmFibreTransform f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂
    hfl₂ hR hR₁ hR₂
  have hE' := dbCoh_le_and_perf_le_inverseImage_fibreTransform f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂
    hE hE₁ hE₂
  let eF' := eF ≪≫ Functor.isoWhiskerLeft _
    (eqToIso (IntegralTransform.fibreTransform_eq f₁ f₂ t E.obj))
  rw [hu, fibreTransformSg_eq, transformSg_eq]
  exact (full_and_faithful_dsgMap_iff hE'.1 hR'.1 eF' eG adj' hE'.2 hR'.2).trans
    ⟨fun h ↦ h _ hG₁T, trW_unit_app_of_triangEnvelope_eq_top hE'.1 hR'.1 eF' eG adj' hgen⟩

include hE₁ in
/-- **The criterion on the cone of the counit after base change** ([Lan26g, Lemma 4.10])**.**  In
the adjoint situation let `t : T ⟶ S'` be quasi-affine, with `T` Noetherian, and let
`G₂ ∈ D^b_coh(Y₂)` be such that `Lt₂^*G₂` is a classical generator of `D^b_coh(Y₂ ×_{S'} T)`.  Then
`Φ_{(E_R)_T}^sg` is fully faithful if and only if `Lt₂^*` of the cone of the counit `ε_{G₂}` of
`Φ_E ⊣ Φ_{E_R}` is perfect. -/
theorem full_and_faithful_symmFibreTransformSg_iff (G₂ : D B S hS Y₂) (hG₂ : DbCoh Y₂ G₂)
    (hG₂T : DbCoh _ ((pull (pullback.fst f₂ t)).obj G₂))
    (hgen : (ObjectProperty.singleton (⟨_, hG₂T⟩ : (DbCoh _).FullSubcategory)).triangEnvelope =
      ⊤) :
    (symmFibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ) hR₁ hR₂).Full ∧
        (symmFibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ) hR₁ hR₂).Faithful ↔
      (Perf _).trW ((pull (pullback.fst f₂ t)).map
        (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom) := by
  obtain ⟨F, G, eF, eG, adj', -, hc⟩ := exists_adjunction_trW_unit_app_iff f₁ f₂ t hS' hT ht hf₁
    hfl₁ hf₂ hfl₂ E hE.isPseudoCoherent hE₂ adjZ adj
  have hR := dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  have hR' := dbCoh_le_and_perf_le_inverseImage_symmFibreTransform f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂
    hfl₂ hR hR₁ hR₂
  have hE' := dbCoh_le_and_perf_le_inverseImage_fibreTransform f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂
    hE hE₁ hE₂
  let eF' := eF ≪≫ Functor.isoWhiskerLeft _
    (eqToIso (IntegralTransform.fibreTransform_eq f₁ f₂ t E.obj))
  rw [hc, symmFibreTransformSg_eq, symmTransformSg_eq]
  exact (full_and_faithful_dsgMap_rightAdjoint_iff hE'.1 hR'.1 eF' eG adj' hE'.2 hR'.2).trans
    ⟨fun h ↦ h _ hG₂T, trW_counit_app_of_triangEnvelope_eq_top hE'.1 hR'.1 eF' eG adj' hgen⟩

include hR₁ hR₂ in
/-- **The criterion of Lemma 4.10 after base change, for equivalences.**  In the situation of
`full_and_faithful_fibreTransformSg_iff` and `full_and_faithful_symmFibreTransformSg_iff`,
`Φ_{E_T}^sg` is an equivalence if and only if `Lt₁^*` of the cone of `η_{G₁}` and `Lt₂^*` of the
cone of `ε_{G₂}` are perfect. -/
theorem isEquivalence_fibreTransformSg_iff (G₁ : D B S hS Y₁) (hG₁ : DbCoh Y₁ G₁)
    (hG₁T : DbCoh _ ((pull (pullback.fst f₁ t)).obj G₁))
    (hgen₁ : (ObjectProperty.singleton (⟨_, hG₁T⟩ : (DbCoh _).FullSubcategory)).triangEnvelope =
      ⊤) (G₂ : D B S hS Y₂) (hG₂ : DbCoh Y₂ G₂)
    (hG₂T : DbCoh _ ((pull (pullback.fst f₂ t)).obj G₂))
    (hgen₂ : (ObjectProperty.singleton (⟨_, hG₂T⟩ : (DbCoh _).FullSubcategory)).triangEnvelope =
      ⊤) :
    (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂).IsEquivalence ↔
      (Perf _).trW ((pull (pullback.fst f₁ t)).map
          (adj.unit.app ⟨G₁, dbCoh_le_dqc _ hG₁⟩).hom) ∧
        (Perf _).trW ((pull (pullback.fst f₂ t)).map
          (adj.counit.app ⟨G₂, dbCoh_le_dqc _ hG₂⟩).hom) := by
  obtain ⟨F, G, eF, eG, adj', -, -⟩ := exists_adjunction_trW_unit_app_iff f₁ f₂ t hS' hT ht hf₁
    hfl₁ hf₂ hfl₂ E hE.isPseudoCoherent hE₂ adjZ adj
  have hR := dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE hE₂ adjZ
  have hR' := dbCoh_le_and_perf_le_inverseImage_symmFibreTransform f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂
    hfl₂ hR hR₁ hR₂
  have hE' := dbCoh_le_and_perf_le_inverseImage_fibreTransform f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂
    hE hE₁ hE₂
  let eF' := eF ≪≫ Functor.isoWhiskerLeft _
    (eqToIso (IntegralTransform.fibreTransform_eq f₁ f₂ t E.obj))
  obtain ⟨adj''⟩ : Nonempty (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ ⊣
      symmFibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂
        hR hR₁ hR₂) := by
    rw [fibreTransformSg_eq, symmFibreTransformSg_eq, transformSg_eq, symmTransformSg_eq]
    exact ⟨dsgAdjunction hE'.1 hR'.1 eF' eG adj' hE'.2 hR'.2⟩
  rw [adj''.isEquivalence_left_iff, full_and_faithful_fibreTransformSg_iff f₁ f₂ t hS' hT ht hf₁
    hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjZ hR₁ hR₂ adj G₁ hG₁ hG₁T hgen₁,
    full_and_faithful_symmFibreTransformSg_iff f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂
      adjZ hR₁ hR₂ adj G₂ hG₂ hG₂T hgen₂]

end Criterion

end DCAG.SingularityCategory
