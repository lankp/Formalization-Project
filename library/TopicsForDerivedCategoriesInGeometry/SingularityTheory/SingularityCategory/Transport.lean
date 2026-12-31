/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Adjoints.ProperProjections
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.CubeComposition
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.BaseChange

/-!
# Iterated base change of the functors on singularity categories

The functor on singularity categories induced by an exact functor `F` depends on `F` up to
isomorphism only, and is compatible with composition.  It follows that the functor induced by an
integral transform does not change, up to equivalences, under isomorphisms of the span.  Applied to
`(Y_i ×_{S'} T) ×_T U ≅ Y_i ×_{S'} U`, this compares the base change of a kernel along `t : T ⟶ S'`
and then along `s : U ⟶ T` with its base change along `s ≫ t`.

## Main definitions

* `DCAG.SingularityCategory.dsgMapIso`, `…dsgMapCompIso`, `…dsgMapIdIso`: functoriality of
  the induced functors.

## Main results

* `DCAG.SingularityCategory.fibreTransformSg_comp_iff`: iterated base change.
* `DCAG.SingularityCategory.fibreTransformSg_iso_comp_iff`: base change along a morphism and
  its composite with an isomorphism.

## Tags

singularity category, integral transform, base change
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.RelativelyPerfect
open DCAG.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Functoriality

variable {X Y Z : AlgebraicSpaces B S hS}

/-- Two functors from `D_sg(X)` are isomorphic if their composites with the quotient functor are. -/
def natIsoOfToDsgComp {C : Type*} [Category* C] {F G : Dsg X ⥤ C}
    (e : toDsg X ⋙ F ≅ toDsg X ⋙ G) : F ≅ G :=
  Localization.liftNatIso (toDsg X) (perfDbCoh X).trW (toDsg X ⋙ F) (toDsg X ⋙ G) F G e

/-- Isomorphic functors on the derived categories induce isomorphic functors on `D_sg`. -/
def dsgMapIso {F G : D B S hS X ⥤ D B S hS Y} [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ]
    [G.IsTriangulated] (e : F ≅ G) (hb : DbCoh X ≤ (DbCoh Y).inverseImage F)
    (hp : Perf X ≤ (Perf Y).inverseImage F) (hb' : DbCoh X ≤ (DbCoh Y).inverseImage G)
    (hp' : Perf X ≤ (Perf Y).inverseImage G) : dsgMap F hb hp ≅ dsgMap G hb' hp' :=
  let e' : dbCohMap F hb ≅ dbCohMap G hb' :=
    NatIso.ofComponents (fun A ↦ ObjectProperty.isoMk _ (e.app A.obj))
      fun f ↦ ObjectProperty.hom_ext _ (e.hom.naturality f.hom)
  natIsoOfToDsgComp (toDsgCompDsgMapIso F hb hp ≪≫ Functor.isoWhiskerRight e' _ ≪≫
    (toDsgCompDsgMapIso G hb' hp').symm)

/-- The functor on `D_sg` induced by a composite is the composite of the induced functors. -/
def dsgMapCompIso (F : D B S hS X ⥤ D B S hS Y) (G : D B S hS Y ⥤ D B S hS Z) [F.CommShift ℤ]
    [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated] (hb : DbCoh X ≤ (DbCoh Y).inverseImage F)
    (hp : Perf X ≤ (Perf Y).inverseImage F) (hb' : DbCoh Y ≤ (DbCoh Z).inverseImage G)
    (hp' : Perf Y ≤ (Perf Z).inverseImage G) :
    dsgMap (F ⋙ G) (fun _ h ↦ hb' _ (hb _ h)) (fun _ h ↦ hp' _ (hp _ h)) ≅
      dsgMap F hb hp ⋙ dsgMap G hb' hp' :=
  natIsoOfToDsgComp (toDsgCompDsgMapIso (F ⋙ G) _ _ ≪≫
    Functor.isoWhiskerLeft (dbCohMap F hb) (toDsgCompDsgMapIso G hb' hp').symm ≪≫
    Functor.isoWhiskerRight (toDsgCompDsgMapIso F hb hp).symm (dsgMap G hb' hp'))

/-- The functor on `D_sg` induced by the identity is the identity. -/
def dsgMapIdIso (hb : DbCoh X ≤ (DbCoh X).inverseImage (𝟭 _))
    (hp : Perf X ≤ (Perf X).inverseImage (𝟭 _)) : dsgMap (𝟭 (D B S hS X)) hb hp ≅ 𝟭 _ :=
  natIsoOfToDsgComp (toDsgCompDsgMapIso (𝟭 _) hb hp)

/-- The derived pullback along an isomorphism of algebraic spaces preserves `D^b_coh` and `Perf`. -/
theorem dbCoh_le_and_perf_le_inverseImage_pull_iso (e : X ≅ Y) :
    DbCoh Y ≤ (DbCoh X).inverseImage (pull e.hom) ∧ Perf Y ≤ (Perf X).inverseImage (pull e.hom) :=
  ⟨fun _ h ↦ dbCoh_pull_iso e h, fun _ h ↦ DCAG.Perfectness.perf_pull e.hom h⟩

/-- The functor on `D_sg` induced by the derived pullback along an isomorphism is an equivalence. -/
theorem isEquivalence_dsgMap_pull_iso (e : X ≅ Y) :
    (dsgMap (pull e.hom) (dbCoh_le_and_perf_le_inverseImage_pull_iso e).1
      (dbCoh_le_and_perf_le_inverseImage_pull_iso e).2).IsEquivalence := by
  have h := dbCoh_le_and_perf_le_inverseImage_pull_iso e
  have h' := dbCoh_le_and_perf_le_inverseImage_pull_iso e.symm
  let i : 𝟭 _ ≅ pull e.hom ⋙ pull e.symm.hom := pullHomInvIso e
  let j : pull e.symm.hom ⋙ pull e.hom ≅ 𝟭 _ := pullInvHomIso e
  exact (CategoryTheory.Equivalence.mk (dsgMap (pull e.hom) h.1 h.2)
    (dsgMap (pull e.symm.hom) h'.1 h'.2)
    ((dsgMapIdIso (fun _ h ↦ h) (fun _ h ↦ h)).symm ≪≫
      dsgMapIso i _ _ _ _ ≪≫ dsgMapCompIso _ _ h.1 h.2 h'.1 h'.2)
    ((dsgMapCompIso _ _ h'.1 h'.2 h.1 h.2).symm ≪≫
      dsgMapIso j _ _ (fun _ h ↦ h) (fun _ h ↦ h) ≪≫
        dsgMapIdIso _ _)).isEquivalence_functor

/-- A functor on `D_sg` induced by `F'` is fully faithful, respectively an equivalence, if and only
if the one induced by `F` is, when `F'` is obtained from `F` by composition with derived pullbacks
along isomorphisms. -/
private theorem full_and_faithful_and_isEquivalence_dsgMap_iff_of_iso
    {X' Y' : AlgebraicSpaces B S hS}
    (e₁ : X ≅ X') (e₂ : Y' ≅ Y) {F : D B S hS X ⥤ D B S hS Y} {F' : D B S hS X' ⥤ D B S hS Y'}
    [F.CommShift ℤ] [F.IsTriangulated] [F'.CommShift ℤ] [F'.IsTriangulated]
    (i : F' ≅ pull e₁.hom ⋙ F ⋙ pull e₂.hom) (hb : DbCoh X ≤ (DbCoh Y).inverseImage F)
    (hp : Perf X ≤ (Perf Y).inverseImage F) (hb' : DbCoh X' ≤ (DbCoh Y').inverseImage F')
    (hp' : Perf X' ≤ (Perf Y').inverseImage F') :
    ((dsgMap F hb hp).Full ∧ (dsgMap F hb hp).Faithful ↔
        (dsgMap F' hb' hp').Full ∧ (dsgMap F' hb' hp').Faithful) ∧
      ((dsgMap F hb hp).IsEquivalence ↔ (dsgMap F' hb' hp').IsEquivalence) := by
  have h₁ := dbCoh_le_and_perf_le_inverseImage_pull_iso e₁
  have h₂ := dbCoh_le_and_perf_le_inverseImage_pull_iso e₂
  have := isEquivalence_dsgMap_pull_iso e₁
  have := isEquivalence_dsgMap_pull_iso e₂
  let j : dsgMap F' hb' hp' ≅
      dsgMap (pull e₁.hom) h₁.1 h₁.2 ⋙ dsgMap F hb hp ⋙ dsgMap (pull e₂.hom) h₂.1 h₂.2 :=
    dsgMapIso i _ _ _ _ ≪≫ dsgMapCompIso (pull e₁.hom) (F ⋙ pull e₂.hom) h₁.1 h₁.2
      (fun _ h ↦ h₂.1 _ (hb _ h)) (fun _ h ↦ h₂.2 _ (hp _ h)) ≪≫
        Functor.isoWhiskerLeft _ (dsgMapCompIso F (pull e₂.hom) hb hp h₂.1 h₂.2)
  refine ⟨⟨fun ⟨_, _⟩ ↦ ⟨.of_iso j.symm, .of_iso j.symm⟩, fun ⟨_, _⟩ ↦ ?_⟩,
    ⟨fun _ ↦ Functor.isEquivalence_of_iso j.symm, fun _ ↦ ?_⟩⟩
  · have := Functor.Full.of_iso j
    have := Functor.Faithful.of_iso j
    let k : (dsgMap (pull e₁.hom) h₁.1 h₁.2).inv ⋙ dsgMap (pull e₁.hom) h₁.1 h₁.2 ⋙
        dsgMap F hb hp ⋙ dsgMap (pull e₂.hom) h₂.1 h₂.2 ≅
          dsgMap F hb hp ⋙ dsgMap (pull e₂.hom) h₂.1 h₂.2 :=
      (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (dsgMap (pull e₁.hom) h₁.1 h₁.2).asEquivalence.counitIso _ ≪≫
          Functor.leftUnitor _
    have := Functor.Full.of_iso k
    have := Functor.Faithful.of_iso k
    exact ⟨.of_comp_faithful _ (dsgMap (pull e₂.hom) h₂.1 h₂.2),
      .of_comp _ (dsgMap (pull e₂.hom) h₂.1 h₂.2)⟩
  · have := Functor.isEquivalence_of_iso j
    have := Functor.isEquivalence_of_comp_left (dsgMap (pull e₁.hom) h₁.1 h₁.2)
      (dsgMap F hb hp ⋙ dsgMap (pull e₂.hom) h₂.1 h₂.2)
    exact Functor.isEquivalence_of_comp_right _ (dsgMap (pull e₂.hom) h₂.1 h₂.2)

/-- A functor on `D_sg` induced by `F'` is fully faithful, respectively an equivalence, if the one
induced by `F` is, when `F'` is obtained from `F` by composition with derived pullbacks along
isomorphisms. -/
theorem full_and_faithful_and_isEquivalence_dsgMap_of_iso {X' Y' : AlgebraicSpaces B S hS}
    (e₁ : X ≅ X') (e₂ : Y' ≅ Y) {F : D B S hS X ⥤ D B S hS Y} {F' : D B S hS X' ⥤ D B S hS Y'}
    [F.CommShift ℤ] [F.IsTriangulated] [F'.CommShift ℤ] [F'.IsTriangulated]
    (i : F' ≅ pull e₁.hom ⋙ F ⋙ pull e₂.hom) (hb : DbCoh X ≤ (DbCoh Y).inverseImage F)
    (hp : Perf X ≤ (Perf Y).inverseImage F) (hb' : DbCoh X' ≤ (DbCoh Y').inverseImage F')
    (hp' : Perf X' ≤ (Perf Y').inverseImage F') :
    ((dsgMap F hb hp).Full ∧ (dsgMap F hb hp).Faithful →
        (dsgMap F' hb' hp').Full ∧ (dsgMap F' hb' hp').Faithful) ∧
      ((dsgMap F hb hp).IsEquivalence → (dsgMap F' hb' hp').IsEquivalence) :=
  have h := full_and_faithful_and_isEquivalence_dsgMap_iff_of_iso e₁ e₂ i hb hp hb' hp'
  ⟨h.1.1, h.2.1⟩

end Functoriality

section Iterated

variable {S' Y₁ Y₂ T U : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (t : T ⟶ S') (s : U ⟶ T) (hS' : IsNoetherianSpace S')
  (hT : IsNoetherianSpace T) (hU : IsNoetherianSpace U)
  (hs : AlgebraicSpace.IsQuasiAffineHom s)
  (hst : AlgebraicSpace.IsQuasiAffineHom (s ≫ t)) (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
  (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)
  (hKT : DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ t K))
  (h₁T : IsRelPerfOverFst (pullback.snd f₁ t) (pullback.snd f₂ t)
    (IntegralTransform.baseChangeKernel f₁ f₂ t K))
  (h₂T : IsRelPerfOverSnd (pullback.snd f₁ t) (pullback.snd f₂ t)
    (IntegralTransform.baseChangeKernel f₁ f₂ t K))

/-- **Iterated base change on singularity categories.**  Let `K` be a kernel on `Y₁ ×_{S'} Y₂` and
`K_T` its base change along `t : T ⟶ S'`, relatively perfect over the factors.  For `s : U ⟶ T` with
`s` and `s ≫ t` quasi-affine, the functors `Φ_{(K_T)_U}^sg` and `Φ_{K_U}^sg` are fully faithful at
the same time, and equivalences at the same time. -/
theorem fibreTransformSg_comp_iff :
    ((fibreTransformSg (pullback.snd f₁ t) (pullback.snd f₂ t) s hT hU hs (isProperHom_snd hf₁)
            (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂) (isFlatHom_snd f₂ t hfl₂) hKT h₁T
            h₂T).Full ∧
          (fibreTransformSg (pullback.snd f₁ t) (pullback.snd f₂ t) s hT hU hs
            (isProperHom_snd hf₁) (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂)
            (isFlatHom_snd f₂ t hfl₂) hKT h₁T h₂T).Faithful ↔
        (fibreTransformSg f₁ f₂ (s ≫ t) hS' hU hst hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
          (fibreTransformSg f₁ f₂ (s ≫ t) hS' hU hst hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful) ∧
      ((fibreTransformSg (pullback.snd f₁ t) (pullback.snd f₂ t) s hT hU hs (isProperHom_snd hf₁)
            (isFlatHom_snd f₁ t hfl₁) (isProperHom_snd hf₂) (isFlatHom_snd f₂ t hfl₂) hKT h₁T
            h₂T).IsEquivalence ↔
        (fibreTransformSg f₁ f₂ (s ≫ t) hS' hU hst hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence) := by
  let φ₁ := pullbackLeftPullbackSndIso f₁ t s
  let φ₂ := pullbackLeftPullbackSndIso f₂ t s
  let ψ := cubeIso f₁ f₂ t s
  let κ := baseChangeKernelCompIso f₁ f₂ t s K
  have w₁ := (cubeIso_hom_fst f₁ f₂ t s).symm
  have w₂ := (cubeIso_hom_snd f₁ f₂ t s).symm
  have h := dbCoh_le_and_perf_le_inverseImage_fibreTransform f₁ f₂ (s ≫ t) hS' hU hst hf₁ hfl₁ hf₂
    hfl₂ hK h₁ h₂
  have hT' := dbCoh_le_and_perf_le_inverseImage_fibreTransform (pullback.snd f₁ t)
    (pullback.snd f₂ t) s hT hU hs (isProperHom_snd hf₁) (isFlatHom_snd f₁ t hfl₁)
    (isProperHom_snd hf₂) (isFlatHom_snd f₂ t hfl₂) hKT h₁T h₂T
  have a := full_and_faithful_and_isEquivalence_dsgMap_iff_of_iso φ₁.symm φ₂
    (spanTransformIso _ _ _ _ _ _ φ₁ φ₂ ψ w₁ w₂ κ)
    h.1 h.2 hT'.1 hT'.2
  simp only [fibreTransformSg_eq, transformSg_eq]
  exact ⟨a.1.symm, a.2.symm⟩

end Iterated

section IsoComp

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S') (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
  (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {K : D B S hS (pullback f₁ f₂)} (hK : DbCoh _ K)
  (h₁ : IsRelPerfOverFst f₁ f₂ K) (h₂ : IsRelPerfOverSnd f₁ f₂ K)

/-- The functor of a base change on singularity categories depends on the morphism only through its
value. -/
theorem fibreTransformSg_congr {U : AlgebraicSpaces B S hS} {a b : U ⟶ S'} (h : a = b)
    (hU : IsNoetherianSpace U) (ha : AlgebraicSpace.IsQuasiAffineHom a)
    (hb : AlgebraicSpace.IsQuasiAffineHom b) :
    ((fibreTransformSg f₁ f₂ a hS' hU ha hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
          (fibreTransformSg f₁ f₂ a hS' hU ha hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful ↔
        (fibreTransformSg f₁ f₂ b hS' hU hb hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
          (fibreTransformSg f₁ f₂ b hS' hU hb hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful) ∧
      ((fibreTransformSg f₁ f₂ a hS' hU ha hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence ↔
        (fibreTransformSg f₁ f₂ b hS' hU hb hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence) := by
  subst h
  exact ⟨Iff.rfl, Iff.rfl⟩

/-- One direction of `fibreTransformSg_iso_comp_iff`. -/
private theorem fibreTransformSg_iso_comp {T U : AlgebraicSpaces B S hS} (e : U ≅ T) (t : T ⟶ S')
    (hT : IsNoetherianSpace T) (hU : IsNoetherianSpace U)
    (ht : AlgebraicSpace.IsQuasiAffineHom t)
    (het : AlgebraicSpace.IsQuasiAffineHom (e.hom ≫ t)) :
    ((fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
          (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful →
        (fibreTransformSg f₁ f₂ (e.hom ≫ t) hS' hU het hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
          (fibreTransformSg f₁ f₂ (e.hom ≫ t) hS' hU het hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful) ∧
      ((fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence →
        (fibreTransformSg f₁ f₂ (e.hom ≫ t) hS' hU het hf₁ hfl₁ hf₂ hfl₂ hK h₁
          h₂).IsEquivalence) := by
  -- the isomorphisms `Y_i ×_{S'} U ≅ Y_i ×_{S'} T` and that of the products
  let φ {Y : AlgebraicSpaces B S hS} (f : Y ⟶ S') : pullback f (e.hom ≫ t) ≅ pullback f t :=
    asIso (pullback.map f (e.hom ≫ t) f t (𝟙 _) e.hom (𝟙 _) (by simp) (by simp))
  have hφ {Y : AlgebraicSpaces B S hS} (f : Y ⟶ S') :
      pullback.snd f (e.hom ≫ t) ≫ e.hom = (φ f).hom ≫ pullback.snd f t :=
    (pullback.lift_snd _ _ _).symm
  let ψ : pullback (pullback.snd f₁ (e.hom ≫ t)) (pullback.snd f₂ (e.hom ≫ t)) ≅
      pullback (pullback.snd f₁ t) (pullback.snd f₂ t) :=
    asIso (pullback.map _ _ _ _ (φ f₁).hom (φ f₂).hom e.hom (hφ f₁) (hφ f₂))
  have hψ : cubeMap f₁ f₂ (e.hom ≫ t) = ψ.hom ≫ cubeMap f₁ f₂ t := by
    apply pullback.hom_ext <;> simp [cubeMap_eq, ψ, φ]
  let κ : IntegralTransform.baseChangeKernel f₁ f₂ (e.hom ≫ t) K ≅
    (pull ψ.hom).obj (IntegralTransform.baseChangeKernel f₁ f₂ t K) :=
    eqToIso (congrArg (fun a ↦ (pull a).obj K) hψ) ≪≫
      (DCAG.BaseChange.pullComp B S hS ψ.hom (cubeMap f₁ f₂ t)).app K
  have h := dbCoh_le_and_perf_le_inverseImage_fibreTransform f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK
    h₁ h₂
  have h' := dbCoh_le_and_perf_le_inverseImage_fibreTransform f₁ f₂ (e.hom ≫ t) hS' hU het hf₁ hfl₁
    hf₂ hfl₂ hK h₁ h₂
  simp only [fibreTransformSg_eq, transformSg_eq]
  exact full_and_faithful_and_isEquivalence_dsgMap_of_iso (φ f₁).symm (φ f₂)
    (spanTransformIso _ _ _ _ _ _ (φ f₁) (φ f₂) ψ (pullback.lift_fst _ _ _).symm
      (pullback.lift_snd _ _ _).symm κ) h.1 h.2 h'.1 h'.2

/-- The functors on singularity categories of the base changes of a kernel along `t : T ⟶ S'` and
along `e ≫ t`, for an isomorphism `e : U ≅ T`, are fully faithful at the same time, and equivalences
at the same time. -/
theorem fibreTransformSg_iso_comp_iff {T U : AlgebraicSpaces B S hS} (e : U ≅ T) (t : T ⟶ S')
    (hT : IsNoetherianSpace T) (hU : IsNoetherianSpace U)
    (ht : AlgebraicSpace.IsQuasiAffineHom t)
    (het : AlgebraicSpace.IsQuasiAffineHom (e.hom ≫ t)) :
    ((fibreTransformSg f₁ f₂ (e.hom ≫ t) hS' hU het hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
          (fibreTransformSg f₁ f₂ (e.hom ≫ t) hS' hU het hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful ↔
        (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Full ∧
          (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).Faithful) ∧
      ((fibreTransformSg f₁ f₂ (e.hom ≫ t) hS' hU het hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence ↔
        (fibreTransformSg f₁ f₂ t hS' hT ht hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂).IsEquivalence) := by
  have ht' : t = e.symm.hom ≫ e.hom ≫ t := (e.inv_hom_id_assoc t).symm
  have hq : AlgebraicSpace.IsQuasiAffineHom (e.symm.hom ≫ e.hom ≫ t) := ht' ▸ ht
  have a := fibreTransformSg_iso_comp f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ e t hT hU ht het
  have b := fibreTransformSg_iso_comp f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ e.symm (e.hom ≫ t) hU hT
    het hq
  have c := fibreTransformSg_congr f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hK h₁ h₂ ht' hT ht hq
  exact ⟨⟨fun h ↦ c.1.2 (b.1 h), a.1⟩, ⟨fun h ↦ c.2.2 (b.2 h), a.2⟩⟩

end IsoComp

end DCAG.SingularityCategory
