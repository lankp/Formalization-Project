/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.PreservationCriterion
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.AdjointKernel
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.ProperProjections
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Transport
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.CubeComposition
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Basic

/-!
# Adjoint integral transforms on singularity categories

Let `f_i : Y_i ⟶ S'` be proper morphisms to a Noetherian algebraic space and let
`E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` be relatively perfect over each `Y_i`.  Then `Φ_E` induces a functor
`Φ_E^sg : D_sg(Y₁) ⥤ D_sg(Y₂)`.  Let the kernel `E_R = 𝐑𝓗om(E, p₂^!𝒪_{Y₂})` of the right adjoint of
`Φ_E` be relatively perfect over each `Y_i` too.  This is the *adjoint situation* of the docstrings
below ([Lan26g, Setup 4.2]).  Then `Φ_E^sg` is left adjoint to `Φ_{E_R}^sg`, and each of the two is
fully faithful if and only if the cones of the unit, respectively of the counit, of `Φ_E ⊣ Φ_{E_R}`
are perfect on `D^b_coh`.

## Main definitions

* `DCAG.SingularityCategory.transformSg`: the functor `Φ_E^sg : D_sg(Y₁) ⥤ D_sg(Y₂)`.
* `DCAG.SingularityCategory.symmTransformSg`: the functor `D_sg(Y₂) ⥤ D_sg(Y₁)` induced by
  the integral transform in the other direction.
* `DCAG.SingularityCategory.dsgAdjunction`: the adjunction on `D_sg` induced by an
  adjunction on `D_qc`.

## Main results

* `DCAG.SingularityCategory.nonempty_transformSg_adjunction`: `Φ_E^sg` is left adjoint to
  `Φ_{E_R}^sg`.
* `DCAG.SingularityCategory.full_and_faithful_transformSg_iff`: `Φ_E^sg` is fully faithful if and
  only if the cones of the unit are perfect on `D^b_coh(Y₁)` (Lemma 4.3).
* `DCAG.SingularityCategory.full_and_faithful_symmTransformSg_iff`: the same for `Φ_{E_R}^sg` and
  the counit (Lemma 4.4).
* `DCAG.SingularityCategory.full_and_faithful_transformSg_iff_trW_unit_app`,
  `…full_and_faithful_symmTransformSg_iff_trW_counit_app` (Lemma 4.10): it is enough to test the
  cones on a classical
  generator of `D^b_coh`.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*, Setup 4.2, Lemmas 4.3, 4.4
  and 4.10.
* [GL26, Corollary 1.4, Proposition 9.3].
* [Stacks] The Stacks Project, Tags 05RI and 07RB.

## Tags

singularity category, integral transform, adjunction, fully faithful, relatively perfect
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.RelativelyPerfect
open DCAG.BaseChange DCAG.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Adjunction

variable {Y₁ Y₂ : AlgebraicSpaces B S hS} {T : D B S hS Y₁ ⥤ D B S hS Y₂}
  {U : D B S hS Y₂ ⥤ D B S hS Y₁} (hb : DbCoh Y₁ ≤ (DbCoh Y₂).inverseImage T)
  (hb' : DbCoh Y₂ ≤ (DbCoh Y₁).inverseImage U)
  {F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
  {G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
  (eF : F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ T) (eG : G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ U) (adj : F ⊣ G)

/-- A functor `F` on `D_qc` that lifts `T` agrees on `D^b_coh` with the functor induced by `T`. -/
def isoDbCohMap : ObjectProperty.ιOfLE dbCoh_le_dqc ⋙ F ≅
    dbCohMap T hb ⋙ ObjectProperty.ιOfLE dbCoh_le_dqc :=
  ((Dqc Y₂).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.isoWhiskerLeft (ObjectProperty.ιOfLE dbCoh_le_dqc) eF)

/-- An adjunction between functors on `D_qc` that lift functors preserving `D^b_coh` restricts to
`D^b_coh`. -/
def dbCohAdjunction : dbCohMap T hb ⊣ dbCohMap U hb' :=
  adj.restrictFullyFaithful (ObjectProperty.fullyFaithfulιOfLE dbCoh_le_dqc)
    (ObjectProperty.fullyFaithfulιOfLE dbCoh_le_dqc) (isoDbCohMap hb eF) (isoDbCohMap hb' eG)

/-- The cone of the unit of the adjunction on `D^b_coh` is perfect if and only if the cone of the
unit of the adjunction on `D_qc` is. -/
theorem trW_dbCohAdjunction_unit_app_iff (A : (DbCoh Y₁).FullSubcategory) :
    (perfDbCoh Y₁).trW ((dbCohAdjunction hb hb' eF eG adj).unit.app A) ↔
      (Perf Y₁).trW (adj.unit.app ⟨A.obj, dbCoh_le_dqc _ A.property⟩).hom := by
  rw [trW_perfDbCoh_iff]
  let e := G.mapIso ((isoDbCohMap hb eF).app A) ≪≫
    (isoDbCohMap hb' eG).app ((dbCohMap T hb).obj A)
  have h := congrArg (·.hom) (adj.map_restrictFullyFaithful_unit_app
    (ObjectProperty.fullyFaithfulιOfLE dbCoh_le_dqc)
    (ObjectProperty.fullyFaithfulιOfLE dbCoh_le_dqc) (isoDbCohMap hb eF) (isoDbCohMap hb' eG) A)
  exact ((Perf Y₁).trW.arrow_mk_iso_iff (Arrow.isoMk
    (f := .mk (adj.unit.app ⟨A.obj, dbCoh_le_dqc _ A.property⟩).hom)
    (g := .mk ((dbCohAdjunction hb hb' eF eG adj).unit.app A).hom)
    (Iso.refl _) ((Dqc Y₁).ι.mapIso e) ((Category.id_comp _).trans h))).symm

/-- The cone of the counit of the adjunction on `D^b_coh` is perfect if and only if the cone of the
counit of the adjunction on `D_qc` is. -/
theorem trW_dbCohAdjunction_counit_app_iff (A : (DbCoh Y₂).FullSubcategory) :
    (perfDbCoh Y₂).trW ((dbCohAdjunction hb hb' eF eG adj).counit.app A) ↔
      (Perf Y₂).trW (adj.counit.app ⟨A.obj, dbCoh_le_dqc _ A.property⟩).hom := by
  rw [trW_perfDbCoh_iff]
  let e := (isoDbCohMap hb eF).symm.app ((dbCohMap U hb').obj A) ≪≫
    F.mapIso ((isoDbCohMap hb' eG).symm.app A)
  have h := congrArg (·.hom) (adj.map_restrictFullyFaithful_counit_app
    (ObjectProperty.fullyFaithfulιOfLE dbCoh_le_dqc)
    (ObjectProperty.fullyFaithfulιOfLE dbCoh_le_dqc) (isoDbCohMap hb eF) (isoDbCohMap hb' eG) A)
  rw [← Category.assoc] at h
  exact (Perf Y₂).trW.arrow_mk_iso_iff (Arrow.isoMk ((Dqc Y₂).ι.mapIso e) (Iso.refl _)
    (h.symm.trans (Category.comp_id _).symm))

variable [T.CommShift ℤ] [T.IsTriangulated] [U.CommShift ℤ] [U.IsTriangulated]
  (hp : Perf Y₁ ≤ (Perf Y₂).inverseImage T) (hp' : Perf Y₂ ≤ (Perf Y₁).inverseImage U)

/-- The adjunction on the singularity categories induced by an adjunction on `D_qc`. -/
def dsgAdjunction : dsgMap T hb hp ⊣ dsgMap U hb' hp' :=
  (dbCohAdjunction hb hb' eF eG adj).mapVerdierQuotient (A := perfDbCoh Y₁) (B := perfDbCoh Y₂)
    _ _ _ _

include hb' hp' eF eG in
/-- The functor induced on `D_sg` by the left adjoint is fully faithful if and only if the cone of
the unit is perfect at each object of `D^b_coh`. -/
theorem full_and_faithful_dsgMap_iff :
    (dsgMap T hb hp).Full ∧ (dsgMap T hb hp).Faithful ↔ ∀ (A : D B S hS Y₁) (hA : DbCoh Y₁ A),
      (Perf Y₁).trW (adj.unit.app ⟨A, dbCoh_le_dqc _ hA⟩).hom := by
  rw [dsgMap_eq]
  exact ((dbCohAdjunction hb hb' eF eG adj).full_and_faithful_mapVerdierQuotient_iff
    (A := perfDbCoh Y₁) (B := perfDbCoh Y₂) (fun _ h ↦ hp _ h) (fun _ h ↦ hp' _ h) _ _).trans
    ⟨fun h A hA ↦ (trW_dbCohAdjunction_unit_app_iff hb hb' eF eG adj ⟨A, hA⟩).1 (h _),
      fun h A ↦ (trW_dbCohAdjunction_unit_app_iff hb hb' eF eG adj A).2 (h _ A.property)⟩

include hb hp eF eG in
/-- The functor induced on `D_sg` by the right adjoint is fully faithful if and only if the cone of
the counit is perfect at each object of `D^b_coh`. -/
theorem full_and_faithful_dsgMap_rightAdjoint_iff :
    (dsgMap U hb' hp').Full ∧ (dsgMap U hb' hp').Faithful ↔
      ∀ (A : D B S hS Y₂) (hA : DbCoh Y₂ A),
        (Perf Y₂).trW (adj.counit.app ⟨A, dbCoh_le_dqc _ hA⟩).hom := by
  rw [dsgMap_eq]
  exact ((dbCohAdjunction hb hb' eF eG adj).full_and_faithful_mapVerdierQuotient_rightAdjoint_iff
    (A := perfDbCoh Y₁) (B := perfDbCoh Y₂) (fun _ h ↦ hp _ h) (fun _ h ↦ hp' _ h) _ _).trans
    ⟨fun h A hA ↦ (trW_dbCohAdjunction_counit_app_iff hb hb' eF eG adj ⟨A, hA⟩).1 (h _),
      fun h A ↦ (trW_dbCohAdjunction_counit_app_iff hb hb' eF eG adj A).2 (h _ A.property)⟩

omit [U.CommShift ℤ] [U.IsTriangulated] in
include eF eG hb hb' in
/-- If the cone of the unit is perfect at a classical generator of `D^b_coh`, then it is perfect at
each object of `D^b_coh`. -/
theorem trW_unit_app_of_triangEnvelope_eq_top {G₁ : (DbCoh Y₁).FullSubcategory}
    (hG₁ : (ObjectProperty.singleton G₁).triangEnvelope = ⊤)
    (h : (Perf Y₁).trW (adj.unit.app ⟨G₁.obj, dbCoh_le_dqc _ G₁.property⟩).hom) (A : D B S hS Y₁)
    (hA : DbCoh Y₁ A) : (Perf Y₁).trW (adj.unit.app ⟨A, dbCoh_le_dqc _ hA⟩).hom := by
  let adj' := dbCohAdjunction hb hb' eF eG adj
  obtain ⟨_, _⟩ := adj'.isTriangulated_and_isStableUnderRetracts_coneMem_unit (perfDbCoh Y₁)
  have h' : adj'.unit.coneMem (perfDbCoh Y₁) G₁ :=
    NatTrans.coneMem_iff.2 <| (trW_dbCohAdjunction_unit_app_iff hb hb' eF eG adj G₁).2 h
  have hle : (ObjectProperty.singleton G₁).triangEnvelope ≤ adj'.unit.coneMem (perfDbCoh Y₁) :=
    (ObjectProperty.triangEnvelope_le_iff _).2 (by simpa using h')
  exact (trW_dbCohAdjunction_unit_app_iff hb hb' eF eG adj ⟨A, hA⟩).1
    (NatTrans.coneMem_iff.1 <| hle _ (by rw [hG₁]; trivial))

omit [U.CommShift ℤ] [U.IsTriangulated] in
include eF eG hb hb' in
/-- If the cone of the counit is perfect at a classical generator of `D^b_coh`, then it is perfect
at each object of `D^b_coh`. -/
theorem trW_counit_app_of_triangEnvelope_eq_top {G₂ : (DbCoh Y₂).FullSubcategory}
    (hG₂ : (ObjectProperty.singleton G₂).triangEnvelope = ⊤)
    (h : (Perf Y₂).trW (adj.counit.app ⟨G₂.obj, dbCoh_le_dqc _ G₂.property⟩).hom) (A : D B S hS Y₂)
    (hA : DbCoh Y₂ A) : (Perf Y₂).trW (adj.counit.app ⟨A, dbCoh_le_dqc _ hA⟩).hom := by
  let adj' := dbCohAdjunction hb hb' eF eG adj
  obtain ⟨_, _⟩ := adj'.isTriangulated_and_isStableUnderRetracts_coneMem_counit (perfDbCoh Y₂)
  have h' : adj'.counit.coneMem (perfDbCoh Y₂) G₂ :=
    NatTrans.coneMem_iff.2 <| (trW_dbCohAdjunction_counit_app_iff hb hb' eF eG adj G₂).2 h
  have hle : (ObjectProperty.singleton G₂).triangEnvelope ≤ adj'.counit.coneMem (perfDbCoh Y₂) :=
    (ObjectProperty.triangEnvelope_le_iff _).2 (by simpa using h')
  exact (trW_dbCohAdjunction_counit_app_iff hb hb' eF eG adj ⟨A, hA⟩).1
    (NatTrans.coneMem_iff.1 <| hle _ (by rw [hG₂]; trivial))

end Adjunction

/-! ### The functors on singularity categories attached to a kernel -/

section Transform

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)

include hS' hf₁ hf₂ in
/-- For `f_i : Y_i ⟶ S'` proper with `S'` Noetherian and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively
perfect over each `Y_i`, `Φ_E` preserves `D^b_coh` and `Perf` ([GL26, Corollary 1.4]). -/
theorem dbCoh_le_and_perf_le_inverseImage_transformOver {E : D B S hS (pullback f₁ f₂)}
    (hE : DbCoh _ E) (h₁ : IsRelPerfOverFst f₁ f₂ E) (h₂ : IsRelPerfOverSnd f₁ f₂ E) :
    DbCoh Y₁ ≤ (DbCoh Y₂).inverseImage (transformOver f₁ f₂ E) ∧
      Perf Y₁ ≤ (Perf Y₂).inverseImage (transformOver f₁ f₂ E) :=
  have hW := isNoetherianSpace_of_isProperHom _
    (isNoetherianSpace_of_isProperHom f₁ hS' hf₁) (isProperHom_fst (f₁ := f₁) hf₂)
  have h := transformOver_preserves_dbCoh_perf_of_isRelativelyPerfect f₁ f₂ hS' hf₁ hf₂
    (DCAG.BaseChange.dminusCoh_of_isPseudoCoherent hW hE.dqc hE.isPseudoCoherent)
  ⟨h.1 h₁, h.2 h₂⟩

include hS' hf₁ hf₂ in
/-- For `f_i : Y_i ⟶ S'` proper with `S'` Noetherian and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively
perfect over each `Y_i`, the integral transform `D(𝒪_{Y₂}) ⥤ D(𝒪_{Y₁})` with kernel `E` preserves
`D^b_coh` and `Perf` ([GL26, Corollary 1.4]). -/
theorem dbCoh_le_and_perf_le_inverseImage_spanTransform {E : D B S hS (pullback f₁ f₂)}
    (hE : DbCoh _ E) (h₁ : IsRelPerfOverFst f₁ f₂ E) (h₂ : IsRelPerfOverSnd f₁ f₂ E) :
    DbCoh Y₂ ≤
        (DbCoh Y₁).inverseImage (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) E) ∧
      Perf Y₂ ≤
        (Perf Y₁).inverseImage (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) E) := by
  have h := dbCoh_le_and_perf_le_inverseImage_transformOver f₂ f₁ hS' hf₂ hf₁
    (dbCoh_pull_iso (pullbackSymmetry f₂ f₁) hE)
    (isRelativelyPerfect_pull_of_isoSquare _ _ (pullbackSymmetry f₂ f₁) (Iso.refl _) (by simp) h₂)
    (isRelativelyPerfect_pull_of_isoSquare _ _ (pullbackSymmetry f₂ f₁) (Iso.refl _) (by simp) h₁)
  let e := spanTransformIsoTransformOverSymm f₁ f₂ E
  exact ⟨fun A hA ↦ (DbCoh Y₁).prop_of_iso (e.app A) (h.1 A hA),
    fun A hA ↦ RingedSite.IsPerfect.of_iso _ (h.2 A hA) (e.app A)⟩

variable {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E) (h₁ : IsRelPerfOverFst f₁ f₂ E)
  (h₂ : IsRelPerfOverSnd f₁ f₂ E)

/-- The functor `Φ_E^sg : D_sg(Y₁) ⥤ D_sg(Y₂)` induced by the integral transform `Φ_E`, for
`f_i : Y_i ⟶ S'` proper with `S'` Noetherian and `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` relatively perfect over
each `Y_i`. -/
def transformSg : Dsg Y₁ ⥤ Dsg Y₂ :=
  dsgMap (transformOver f₁ f₂ E)
    (dbCoh_le_and_perf_le_inverseImage_transformOver f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).1
    (dbCoh_le_and_perf_le_inverseImage_transformOver f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).2

/-- The functor `Φ_E^sg` is the one that `Φ_E` induces on `D_sg`. -/
theorem transformSg_eq : transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂ = dsgMap (transformOver f₁ f₂ E)
    (dbCoh_le_and_perf_le_inverseImage_transformOver f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).1
    (dbCoh_le_and_perf_le_inverseImage_transformOver f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).2 :=
  rfl

/-- The functor `Φ_E^sg : D_sg(Y₂) ⥤ D_sg(Y₁)` in the other direction, induced by the integral
transform `Rp₁_*(Lp₂^*(-) ⊗^L E)`. -/
def symmTransformSg : Dsg Y₂ ⥤ Dsg Y₁ :=
  dsgMap (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) E)
    (dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).1
    (dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).2

/-- The functor `symmTransformSg` is the one that the integral transform in the other direction
induces on `D_sg`. -/
theorem symmTransformSg_eq : symmTransformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂ =
  dsgMap (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) E)
    (dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).1
    (dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).2 :=
  rfl

/-- The functor `Φ_E^sg` is induced by the integral transform `Φ_E`. -/
theorem isInducedOnDsg_transformSg :
    IsInducedOnDsg (transformOver f₁ f₂ E) (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂) :=
  isInducedOnDsg_dsgMap _ _ _

/-- In the situation of `transformSg`, the integral transform `Φ_E` induces a fully faithful functor
on singularity categories if and only if `Φ_E^sg` is fully faithful. -/
theorem isFullyFaithfulOnDsg_transformOver_iff :
    IsFullyFaithfulOnDsg (transformOver f₁ f₂ E) ↔
      (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).Full ∧
        (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).Faithful :=
  isFullyFaithfulOnDsg_iff _ _ _

/-- In the situation of `transformSg`, the integral transform `Φ_E` induces an equivalence of
singularity categories if and only if `Φ_E^sg` is an equivalence. -/
theorem isEquivalenceOnDsg_transformOver_iff :
    IsEquivalenceOnDsg (transformOver f₁ f₂ E) ↔
      (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).IsEquivalence :=
  isEquivalenceOnDsg_iff _ _ _

/-- In the situation of `symmTransformSg`, the integral transform in the other direction induces a
fully faithful functor on singularity categories if and only if `symmTransformSg` is fully
faithful. -/
theorem isFullyFaithfulOnDsg_spanTransform_iff :
    IsFullyFaithfulOnDsg (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) E) ↔
      (symmTransformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).Full ∧
        (symmTransformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).Faithful :=
  isFullyFaithfulOnDsg_iff _ _ _

end Transform

/-! ### The adjoint pair of a relatively perfect kernel -/

section AdjointPair

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
  (E : (Dqc (pullback f₁ f₂)).FullSubcategory) (hE : DbCoh _ E.obj)
  (h₁ : IsRelPerfOverFst f₁ f₂ E.obj) (h₂ : IsRelPerfOverSnd f₁ f₂ E.obj)
  {Q : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjZ : (Dqc (pullback f₁ f₂)).ι ⊣ Q)

include hS' hf₁ hf₂ hE h₂ in
/-- The kernel `E_R = 𝐑𝓗om(E, p₂^!𝒪_{Y₂})` lies in `D^b_coh` ([GL26, Proposition 9.3]). -/
theorem dbCoh_rightAdjointKernel :
    DbCoh _ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj :=
  (DCAG.BaseChange.exists_adjunction_rightAdjointKernel f₁ f₂ hS'
    hf₁ hf₂ E hE.isPseudoCoherent h₂ _ adjZ).2

variable (hR₁ : IsRelPerfOverFst f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj)

/-- **Setup 4.2** (`setup:relatively_perfect_adjoint_pair`), the adjoint pair: let `f_i : Y_i ⟶ S'`
be proper with `S'` Noetherian, and let `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)` and
`E_R = 𝐑𝓗om(E, p₂^!𝒪_{Y₂})` be relatively perfect over each `Y_i`.  Then `Φ_E^sg` is left adjoint to
`Φ_{E_R}^sg`.

Source statement: "Assume that $E_R$ is relatively perfect over each $Y_i$. Applying \cite[Corollary
1.4]{GuisadoVillalgordo/Lank:2026}, both $\Phi_E$ and $\Phi_{E_R}$ induce functors on
$D_{\operatorname{sg}}$, which are respectively denoted as $\Phi_E^{\operatorname{sg}}$ and
$\Phi_{E_R}^{\operatorname{sg}}$. By \Cref{lem:restrict_adjunction_to_Verdier_quotient},
$\Phi_E^{\operatorname{sg}}$ and $\Phi_{E_R}^{\operatorname{sg}}$ form an adjoint pair."  The
statement implies the printed one, where the `f_i` are flat and `S'` is quasi-excellent. -/
@[paper Lan26g "setup:relatively_perfect_adjoint_pair"]
theorem nonempty_transformSg_adjunction :
    Nonempty (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂ ⊣
      symmTransformSg f₁ f₂ hS' hf₁ hf₂
        (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE h₂ adjZ) hR₁ hR₂) := by
  obtain ⟨adj⟩ := (DCAG.BaseChange.exists_adjunction_rightAdjointKernel
    f₁ f₂ hS' hf₁ hf₂ E hE.isPseudoCoherent h₂ _ adjZ).1
    (qcTransform f₁ f₂ hS' hf₁ hf₂ E)
    (qcSymmTransform f₁ f₂ hS' hf₁ hf₂ (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E))
    (DCAG.BaseChange.transformCompιIso _ _ _ _ _)
    (DCAG.BaseChange.transformCompιIso _ _ _ _ _)
  exact ⟨dsgAdjunction _ _ (DCAG.BaseChange.transformCompιIso _ _ _ _ _)
    (DCAG.BaseChange.transformCompιIso _ _ _ _ _) adj _ _⟩

variable {F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
  {G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
  (eF : F ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ transformOver f₁ f₂ E.obj)
  (eG : G ⋙ (Dqc _).ι ≅ (Dqc _).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
    (properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ adjZ E).obj) (adj : F ⊣ G)

include eF eG hR₁ hR₂ in
/-- **Lemma 4.3** (`lem:fully_faithfull_left_adjoint_dsg`): in the adjoint situation, `Φ_E^sg` is
fully faithful if and only if the cone of the unit `η_A` of `Φ_E ⊣ Φ_{E_R}` is perfect for all
`A ∈ D^b_coh(Y₁)`. Here `F` and `G` are functors on `D_qc` lifting `Φ_E` and `Φ_{E_R}`, and `adj` is
any adjunction `F ⊣ G`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. Then
$\Phi_E^{\operatorname{sg}}$ is fully faithful on $D_{\operatorname{sg}}$ if, and only if,
$\operatorname{cone}(\eta_A) \in \operatorname{Perf}(Y_1)$ for all $A\in
D^b_{\operatorname{coh}}(Y_1)$."  The statement implies the printed one, where the `f_i` are flat
and `S'` is quasi-excellent. -/
@[paper Lan26g "lem:fully_faithfull_left_adjoint_dsg"]
theorem full_and_faithful_transformSg_iff :
    (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).Full ∧
        (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).Faithful ↔
      ∀ (A : D B S hS Y₁) (hA : DbCoh Y₁ A),
        (Perf Y₁).trW (adj.unit.app ⟨A, dbCoh_le_dqc _ hA⟩).hom :=
  have h := dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂
    (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE h₂ adjZ) hR₁ hR₂
  full_and_faithful_dsgMap_iff _ h.1 eF eG adj _ h.2

include h₁ eF eG in
/-- **Lemma 4.4** (`lem:fully_faithfull_right_adjoint_dsg`): in the adjoint situation, `Φ_{E_R}^sg`
is fully faithful if and only if the cone of the counit `ε_A` of `Φ_E ⊣ Φ_{E_R}` is perfect for all
`A ∈ D^b_coh(Y₂)`.  Here `F` and `G` are functors on `D_qc` lifting `Φ_E` and `Φ_{E_R}`, and `adj`
is any adjunction `F ⊣ G`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. Then
$\Phi_{E_R}^{\operatorname{sg}}$ is fully faithful on $D_{\operatorname{sg}}$ if, and only if,
$\operatorname{cone}(\epsilon_B) \in \operatorname{Perf}(Y_2)$ for all $B\in
D^b_{\operatorname{coh}}(Y_2)$."  The statement implies the printed one, where the `f_i` are flat
and `S'` is quasi-excellent. -/
@[paper Lan26g "lem:fully_faithfull_right_adjoint_dsg"]
theorem full_and_faithful_symmTransformSg_iff :
    (symmTransformSg f₁ f₂ hS' hf₁ hf₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE h₂ adjZ) hR₁ hR₂).Full ∧
        (symmTransformSg f₁ f₂ hS' hf₁ hf₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE h₂ adjZ) hR₁ hR₂).Faithful ↔
      ∀ (A : D B S hS Y₂) (hA : DbCoh Y₂ A),
        (Perf Y₂).trW (adj.counit.app ⟨A, dbCoh_le_dqc _ hA⟩).hom :=
  have h := dbCoh_le_and_perf_le_inverseImage_transformOver f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂
  full_and_faithful_dsgMap_rightAdjoint_iff h.1 _ eF eG adj h.2 _

include eF eG hR₁ hR₂ in
/-- **Lemma 4.10** (`lem:fully_faithful_iff_cone_of_classical_generator_is_perfect`), the functor
`Φ_E^sg`: in the adjoint situation, let `G₁` be a classical generator of `D^b_coh(Y₁)`.  Then
`Φ_E^sg` is fully faithful if and only if the cone of the unit `η_{G₁}` of `Φ_E ⊣ Φ_{E_R}` is
perfect.  Here `F` and `G` are functors on `D_qc` lifting `Φ_E` and `Φ_{E_R}`, and `adj` is any
adjunction `F ⊣ G`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. Then
$\Phi^{\operatorname{sg}}_E$ (resp.\ $\Phi^{\operatorname{sg}}_{E_R}$) is fully faithful if, and
only if, $\operatorname{cone}(\eta_{G_1})\in \operatorname{Perf}(Y_1)$ (resp.\
$\operatorname{cone}(\epsilon_{G_2})\in \operatorname{Perf}(Y_2)$)."  The statement implies the
printed one, where the `f_i` are flat and `S'` is quasi-excellent. -/
@[paper Lan26g "lem:fully_faithful_iff_cone_of_classical_generator_is_perfect" "(left adjoint)"]
theorem full_and_faithful_transformSg_iff_trW_unit_app {G₁ : (DbCoh Y₁).FullSubcategory}
    (hG₁ : (ObjectProperty.singleton G₁).triangEnvelope = ⊤) :
    (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).Full ∧
        (transformSg f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).Faithful ↔
      (Perf Y₁).trW (adj.unit.app ⟨G₁.obj, dbCoh_le_dqc _ G₁.property⟩).hom :=
  (full_and_faithful_transformSg_iff f₁ f₂ hS' hf₁ hf₂ E hE h₁ h₂ adjZ hR₁ hR₂ eF eG adj).trans
    ⟨fun h ↦ h _ G₁.property, trW_unit_app_of_triangEnvelope_eq_top
      (dbCoh_le_and_perf_le_inverseImage_transformOver f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).1
      (dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂
        (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE h₂ adjZ) hR₁ hR₂).1 eF eG adj hG₁⟩

include h₁ eF eG in
/-- **Lemma 4.10** (`lem:fully_faithful_iff_cone_of_classical_generator_is_perfect`), the functor
`Φ_{E_R}^sg`: in the adjoint situation, let `G₂` be a classical generator of `D^b_coh(Y₂)`.  Then
`Φ_{E_R}^sg` is fully faithful if and only if the cone of the counit `ε_{G₂}` of `Φ_E ⊣ Φ_{E_R}` is
perfect.  Here `F` and `G` are functors on `D_qc` lifting `Φ_E` and `Φ_{E_R}`, and `adj` is any
adjunction `F ⊣ G`.

Source statement: "Assume \Cref{setup:relatively_perfect_adjoint_pair}. Then
$\Phi^{\operatorname{sg}}_E$ (resp.\ $\Phi^{\operatorname{sg}}_{E_R}$) is fully faithful if, and
only if, $\operatorname{cone}(\eta_{G_1})\in \operatorname{Perf}(Y_1)$ (resp.\
$\operatorname{cone}(\epsilon_{G_2})\in \operatorname{Perf}(Y_2)$)."  The statement implies the
printed one, where the `f_i` are flat and `S'` is quasi-excellent. -/
@[paper Lan26g "lem:fully_faithful_iff_cone_of_classical_generator_is_perfect" "(right adjoint)"]
theorem full_and_faithful_symmTransformSg_iff_trW_counit_app {G₂ : (DbCoh Y₂).FullSubcategory}
    (hG₂ : (ObjectProperty.singleton G₂).triangEnvelope = ⊤) :
    (symmTransformSg f₁ f₂ hS' hf₁ hf₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE h₂ adjZ) hR₁ hR₂).Full ∧
        (symmTransformSg f₁ f₂ hS' hf₁ hf₂
          (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE h₂ adjZ) hR₁ hR₂).Faithful ↔
      (Perf Y₂).trW (adj.counit.app ⟨G₂.obj, dbCoh_le_dqc _ G₂.property⟩).hom :=
  (full_and_faithful_symmTransformSg_iff f₁ f₂ hS' hf₁ hf₂ E hE h₁ h₂ adjZ hR₁ hR₂ eF eG
      adj).trans
    ⟨fun h ↦ h _ G₂.property, trW_counit_app_of_triangEnvelope_eq_top
      (dbCoh_le_and_perf_le_inverseImage_transformOver f₁ f₂ hS' hf₁ hf₂ hE h₁ h₂).1
      (dbCoh_le_and_perf_le_inverseImage_spanTransform f₁ f₂ hS' hf₁ hf₂
        (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E hE h₂ adjZ) hR₁ hR₂).1 eF eG adj hG₂⟩

end AdjointPair

end DCAG.SingularityCategory
