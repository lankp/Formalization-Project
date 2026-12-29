/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.ObjectProperty.Yoneda
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctorIso
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.BaseLinear
public import TopicsForDerivedCategoriesInGeometry.Reflexivity.Basic

/-!
# Relative morphisms of perfect objects under fully faithful integral transforms

Let `f₁ : Y₁ ⟶ Z` and `f₂ : Y₂ ⟶ Z` be morphisms of algebraic spaces and `K ∈ D_qc(Y₁ ×_Z Y₂)` a
kernel whose integral transform `Φ_K` is fully faithful on `D_qc` and preserves perfect objects.
Then `Rf₁_* R𝓗om(P, Q) ≅ Rf₂_* R𝓗om(Φ_K(P), Φ_K(Q))`, naturally in `P, Q ∈ Perf(Y₁)`.

## Main definitions

* `DCAG.Invariance.homEquivTensorPush`: `Hom(E, Rf_* R𝓗om(P, Q)) ≃ Hom(Lf^*E ⊗^L P, Q)`.
* `DCAG.Invariance.pushSheafHomIso`,
  `DCAG.Invariance.dualPushSheafHomIso`: the isomorphism above, and its image under
  `R𝓗om(-, 𝒪_Z)`.

## References

* [GL26b, Lemma 4.5]
* [Stacks Project, Tag 001P](https://stacks.math.columbia.edu/tag/001P)
* [Stacks Project, Tag 08J7](https://stacks.math.columbia.edu/tag/08J7)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open DCAG.CategoricalPreliminaries

universe u

namespace DCAG.Invariance

open DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- `Hom(E, Rf_* R𝓗om(P, Q)) ≃ Hom(Lf^*E ⊗^L P, Q)`: the composite of the adjunctions
`Lf^* ⊣ Rf_*` and `- ⊗^L P ⊣ R𝓗om(P, -)` ([Stacks, Tag 08J7]). -/
def homEquivTensorPush (f : Y ⟶ X) (E : D B S hS X) (P Q : D B S hS Y) :
    (E ⟶ (push f).obj (sheafHomObj P Q)) ≃ (tensorObj ((pull f).obj E) P ⟶ Q) :=
  ((pullPushAdj f).homEquiv E (sheafHomObj P Q)).symm.trans
    ((tensorSheafHomAdj P).homEquiv ((pull f).obj E) Q).symm

/-- `homEquivTensorPush` is natural in `E`. -/
theorem homEquivTensorPush_precomp (f : Y ⟶ X) {E' E : D B S hS X} (e : E' ⟶ E)
    (P Q : D B S hS Y) (g : E ⟶ (push f).obj (sheafHomObj P Q)) :
    homEquivTensorPush f E' P Q (e ≫ g) =
      ((tensor Y).map ((pull f).map e)).app P ≫ homEquivTensorPush f E P Q g :=
  (congrArg ((tensorSheafHomAdj P).homEquiv ((pull f).obj E') Q).symm
      ((pullPushAdj f).homEquiv_naturality_left_symm e g)).trans
    ((tensorSheafHomAdj P).homEquiv_naturality_left_symm ((pull f).map e) _)

/-- `homEquivTensorPush` is natural in `Q`. -/
theorem homEquivTensorPush_comp (f : Y ⟶ X) (E : D B S hS X) (P : D B S hS Y)
    {Q Q' : D B S hS Y} (q : Q ⟶ Q') (g : E ⟶ (push f).obj (sheafHomObj P Q)) :
    homEquivTensorPush f E P Q' (g ≫ (push f).map (((AlgebraicSpace.sheafHom Y).obj (op P)).map q))
      =
      homEquivTensorPush f E P Q g ≫ q :=
  (congrArg ((tensorSheafHomAdj P).homEquiv ((pull f).obj E) Q').symm
      ((pullPushAdj f).homEquiv_naturality_right_symm g _)).trans
    ((tensorSheafHomAdj P).homEquiv_naturality_right_symm _ q)

/-- `homEquivTensorPush` is natural in `P`. -/
theorem homEquivTensorPush_comp_left (f : Y ⟶ X) (E : D B S hS X) {P' P : D B S hS Y}
    (x : P' ⟶ P) (Q : D B S hS Y) (g : E ⟶ (push f).obj (sheafHomObj P Q)) :
    homEquivTensorPush f E P' Q (g ≫ (push f).map (((AlgebraicSpace.sheafHom Y).map x.op).app Q)) =
      ((tensor Y).obj ((pull f).obj E)).map x ≫ homEquivTensorPush f E P Q g :=
  (congrArg ((tensorSheafHomAdj P').homEquiv ((pull f).obj E) Q).symm
      ((pullPushAdj f).homEquiv_naturality_right_symm g _)).trans
    (Reflexivity.homEquiv_symm_comp_sheafHom_map x _)

section Invariance

open DCAG.IntegralTransform

open DCAG.Duality

variable {Y₁ Y₂ Z : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ Z) (f₂ : Y₂ ⟶ Z)
  {K : D B S hS (pullback f₁ f₂)} (hK : Dqc _ K)
  (hqc : IsQuasiCompact B S hS (pullback.snd f₁ f₂).hom)
  (hqs : IsQuasiSeparated B S hS (pullback.snd f₁ f₂).hom)
  (hΦ : FullyFaithfulOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ K))

/-- `Hom(Lf₁^*E ⊗^L P, Q) ≃ Hom(Lf₂^*E ⊗^L Φ_K(P), Φ_K(Q))` for `E ∈ D_qc(Z)` and
`P, Q ∈ D_qc(Y₁)`: full faithfulness of `Φ_K` and its linearity over the base. -/
def homEquivTransformOver {E : D B S hS Z} (hE : Dqc Z E) {P Q : D B S hS Y₁} (hP : Dqc Y₁ P)
    (hQ : Dqc Y₁ Q) :
    (tensorObj ((pull f₁).obj E) P ⟶ Q) ≃
      (tensorObj ((pull f₂).obj E) ((transformOver f₁ f₂ K).obj P) ⟶
        (transformOver f₁ f₂ K).obj Q) :=
  (Equiv.ofBijective _ (CategoricalPreliminaries.FullyFaithfulOn.map_bijective hΦ
    (qcohDerived_smallEtaleDerivedTensor Y₁ _ _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS f₁ E hE) hP) hQ)).trans
    (@asIso _ _ _ _ (transformOverLinearMap f₁ f₂ K E P)
      (isIso_transformOverLinearMap f₁ f₂ K hqc hqs hK hE hP)).symm.homFromEquiv

/-- The value of `homEquivTransformOver` at a morphism. -/
theorem homEquivTransformOver_apply {E : D B S hS Z} (hE : Dqc Z E) {P Q : D B S hS Y₁}
    (hP : Dqc Y₁ P) (hQ : Dqc Y₁ Q) (g : tensorObj ((pull f₁).obj E) P ⟶ Q) :
    homEquivTransformOver f₁ f₂ hK hqc hqs hΦ hE hP hQ g =
      transformOverLinearMap f₁ f₂ K E P ≫ (transformOver f₁ f₂ K).map g :=
  rfl

/-- `Hom(E, Rf₁_* R𝓗om(P, Q)) ≃ Hom(E, Rf₂_* R𝓗om(Φ_K(P), Φ_K(Q)))` for `E ∈ D_qc(Z)` and
`P, Q ∈ D_qc(Y₁)`. -/
def homEquivPushSheafHomTransformOver {E : D B S hS Z} (hE : Dqc Z E) {P Q : D B S hS Y₁}
    (hP : Dqc Y₁ P) (hQ : Dqc Y₁ Q) :
    (E ⟶ (push f₁).obj (sheafHomObj P Q)) ≃
      (E ⟶ (push f₂).obj (sheafHomObj ((transformOver f₁ f₂ K).obj P)
        ((transformOver f₁ f₂ K).obj Q))) :=
  (homEquivTensorPush f₁ E P Q).trans
    ((homEquivTransformOver f₁ f₂ hK hqc hqs hΦ hE hP hQ).trans
      (homEquivTensorPush f₂ E _ _).symm)

/-- The characterization of `homEquivPushSheafHomTransformOver`. -/
theorem homEquivTensorPush_homEquivPushSheafHomTransformOver {E : D B S hS Z} (hE : Dqc Z E)
    {P Q : D B S hS Y₁} (hP : Dqc Y₁ P) (hQ : Dqc Y₁ Q)
    (g : E ⟶ (push f₁).obj (sheafHomObj P Q)) :
    homEquivTensorPush f₂ E _ _
        (homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE hP hQ g) =
      transformOverLinearMap f₁ f₂ K E P ≫
          (transformOver f₁ f₂ K).map (homEquivTensorPush f₁ E P Q g) :=
  (homEquivTensorPush f₂ E _ _).apply_symm_apply _

/-- `homEquivPushSheafHomTransformOver` is natural in `E`. -/
theorem homEquivPushSheafHomTransformOver_precomp {E' E : D B S hS Z} (hE' : Dqc Z E')
    (hE : Dqc Z E) {P Q : D B S hS Y₁} (hP : Dqc Y₁ P) (hQ : Dqc Y₁ Q) (e : E' ⟶ E)
    (g : E ⟶ (push f₁).obj (sheafHomObj P Q)) :
    homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE' hP hQ (e ≫ g) =
      e ≫ homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE hP hQ g := by
  apply (homEquivTensorPush f₂ E' _ _).injective
  rw [homEquivTensorPush_homEquivPushSheafHomTransformOver, homEquivTensorPush_precomp,
    homEquivTensorPush_precomp, homEquivTensorPush_homEquivPushSheafHomTransformOver,
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (transformOverLinearMap_naturality_left f₁ f₂ K e P).symm

/-- `homEquivPushSheafHomTransformOver` is natural in `Q`. -/
theorem homEquivPushSheafHomTransformOver_comp {E : D B S hS Z} (hE : Dqc Z E)
    {P Q Q' : D B S hS Y₁} (hP : Dqc Y₁ P) (hQ : Dqc Y₁ Q) (hQ' : Dqc Y₁ Q') (q : Q ⟶ Q')
    (g : E ⟶ (push f₁).obj (sheafHomObj P Q)) :
    homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE hP hQ'
        (g ≫ (push f₁).map (((AlgebraicSpace.sheafHom Y₁).obj (op P)).map q)) =
      homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE hP hQ g ≫
        (push f₂).map (((AlgebraicSpace.sheafHom Y₂).obj (op ((transformOver f₁ f₂ K).obj P))).map
          ((transformOver f₁ f₂ K).map q)) := by
  apply (homEquivTensorPush f₂ E _ _).injective
  rw [homEquivTensorPush_homEquivPushSheafHomTransformOver, homEquivTensorPush_comp,
    homEquivTensorPush_comp, homEquivTensorPush_homEquivPushSheafHomTransformOver,
    Functor.map_comp, Category.assoc]

/-- `homEquivPushSheafHomTransformOver` is natural in `P`. -/
theorem homEquivPushSheafHomTransformOver_comp_left {E : D B S hS Z} (hE : Dqc Z E)
    {P' P Q : D B S hS Y₁} (hP' : Dqc Y₁ P') (hP : Dqc Y₁ P) (hQ : Dqc Y₁ Q) (x : P' ⟶ P)
    (g : E ⟶ (push f₁).obj (sheafHomObj P Q)) :
    homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE hP' hQ
        (g ≫ (push f₁).map (((AlgebraicSpace.sheafHom Y₁).map x.op).app Q)) =
      homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE hP hQ g ≫
        (push f₂).map (((AlgebraicSpace.sheafHom Y₂).map ((transformOver f₁ f₂ K).map x).op).app
          ((transformOver f₁ f₂ K).obj Q)) := by
  apply (homEquivTensorPush f₂ E _ _).injective
  rw [homEquivTensorPush_homEquivPushSheafHomTransformOver, homEquivTensorPush_comp_left,
    homEquivTensorPush_comp_left, homEquivTensorPush_homEquivPushSheafHomTransformOver,
    Functor.map_comp, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ _) (transformOverLinearMap_naturality_right f₁ f₂ K E x).symm

variable (hf₁qc : IsQuasiCompact B S hS f₁.hom) (hf₁qs : IsQuasiSeparated B S hS f₁.hom)
  (hf₂qc : IsQuasiCompact B S hS f₂.hom) (hf₂qs : IsQuasiSeparated B S hS f₂.hom)
  (hperf : ∀ P, Perf Y₁ P → Perf Y₂ ((transformOver f₁ f₂ K).obj P))

/-- `Rf₁_* R𝓗om(P, Q) ≅ Rf₂_* R𝓗om(Φ_K(P), Φ_K(Q))` for `P` and `Q` perfect: the isomorphism with
the values `homEquivPushSheafHomTransformOver` on morphisms from objects of `D_qc(Z)`. -/
def pushSheafHomIsoApp (P Q : (Perf Y₁).FullSubcategory) :
    (push f₁).obj (sheafHomObj P.obj Q.obj) ≅
      (push f₂).obj (sheafHomObj ((transformOver f₁ f₂ K).obj P.obj)
        ((transformOver f₁ f₂ K).obj Q.obj)) :=
  ObjectProperty.isoOfHomEquiv (P := Dqc Z)
    (qcohDerived_derivedModulePushforward_obj B S hS f₁ hf₁qc hf₁qs _
      (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _
        (Duality.perf_sheafHomObj P.property Q.property)))
    (qcohDerived_derivedModulePushforward_obj B S hS f₂ hf₂qc hf₂qs _
      (qcohDerived_of_isPerfect_derivedCategoryB Y₂ _
        (Duality.perf_sheafHomObj (hperf _ P.property) (hperf _ Q.property))))
    (fun _ hE ↦ homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE
      (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ P.property)
      (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ Q.property))
    fun hE' hE e g ↦ homEquivPushSheafHomTransformOver_precomp f₁ f₂ hK hqc hqs hΦ hE' hE _ _ e g

/-- Composition with `pushSheafHomIsoApp` on morphisms from an object of `D_qc(Z)`. -/
theorem comp_pushSheafHomIsoApp_hom (P Q : (Perf Y₁).FullSubcategory) {E : D B S hS Z}
    (hE : Dqc Z E) (g : E ⟶ (push f₁).obj (sheafHomObj P.obj Q.obj)) :
    g ≫ (pushSheafHomIsoApp f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P Q).hom =
      homEquivPushSheafHomTransformOver f₁ f₂ hK hqc hqs hΦ hE
        (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ P.property)
        (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ Q.property) g :=
  ObjectProperty.comp_isoOfHomEquiv_hom _ _ _
    (fun hE' hE e g ↦ homEquivPushSheafHomTransformOver_precomp f₁ f₂ hK hqc hqs hΦ hE' hE _ _ e g)
    hE g

/-- `pushSheafHomIsoApp` is natural in `Q`. -/
theorem pushSheafHomIsoApp_hom_naturality_right (P : (Perf Y₁).FullSubcategory)
    {Q Q' : (Perf Y₁).FullSubcategory} (q : Q ⟶ Q') :
    (push f₁).map (((AlgebraicSpace.sheafHom Y₁).obj (op P.obj)).map q.hom) ≫
        (pushSheafHomIsoApp f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P Q').hom =
      (pushSheafHomIsoApp f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P Q).hom ≫
        (push f₂).map
          (((AlgebraicSpace.sheafHom Y₂).obj (op ((transformOver f₁ f₂ K).obj P.obj))).map
          ((transformOver f₁ f₂ K).map q.hom)) := by
  have hA : Dqc Z ((push f₁).obj (sheafHomObj P.obj Q.obj)) :=
    qcohDerived_derivedModulePushforward_obj B S hS f₁ hf₁qc hf₁qs _
      (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ (perf_sheafHomObj P.property Q.property))
  have h := homEquivPushSheafHomTransformOver_comp f₁ f₂ hK hqc hqs hΦ hA
    (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ P.property)
    (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ Q.property)
    (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ Q'.property) q.hom (𝟙 _)
  rw [← comp_pushSheafHomIsoApp_hom f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P Q hA,
    ← comp_pushSheafHomIsoApp_hom f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P Q' hA] at h
  simpa only [Category.id_comp] using h

/-- `pushSheafHomIsoApp` is natural in `P`. -/
theorem pushSheafHomIsoApp_hom_naturality_left {P' P : (Perf Y₁).FullSubcategory} (x : P' ⟶ P)
    (Q : (Perf Y₁).FullSubcategory) :
    (push f₁).map (((AlgebraicSpace.sheafHom Y₁).map x.hom.op).app Q.obj) ≫
        (pushSheafHomIsoApp f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P' Q).hom =
      (pushSheafHomIsoApp f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P Q).hom ≫
        (push f₂).map (((AlgebraicSpace.sheafHom Y₂).map ((transformOver f₁ f₂ K).map x.hom).op).app
          ((transformOver f₁ f₂ K).obj Q.obj)) := by
  have hA : Dqc Z ((push f₁).obj (sheafHomObj P.obj Q.obj)) :=
    qcohDerived_derivedModulePushforward_obj B S hS f₁ hf₁qc hf₁qs _
      (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ (perf_sheafHomObj P.property Q.property))
  have h := homEquivPushSheafHomTransformOver_comp_left f₁ f₂ hK hqc hqs hΦ hA
    (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ P'.property)
    (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ P.property)
    (qcohDerived_of_isPerfect_derivedCategoryB Y₁ _ Q.property) x.hom (𝟙 _)
  rw [← comp_pushSheafHomIsoApp_hom f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P Q hA,
    ← comp_pushSheafHomIsoApp_hom f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P' Q hA] at h
  simpa only [Category.id_comp] using h

/-- **`Rf₁_* R𝓗om(P, Q) ≅ Rf₂_* R𝓗om(Φ_K(P), Φ_K(Q))`, naturally in `P, Q ∈ Perf(Y₁)`**, for a
kernel `K ∈ D_qc(Y₁ ×_Z Y₂)` whose integral transform is fully faithful on `D_qc` and preserves
perfect objects. -/
def pushSheafHomIso :
    (Perf Y₁).ι.op ⋙ pushSheafHom f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y₁).ι ≅
      ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ pushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K) :=
  NatIso.ofComponents
    (fun P ↦ NatIso.ofComponents
      (fun Q ↦ pushSheafHomIsoApp f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P.unop Q)
      fun q ↦ pushSheafHomIsoApp_hom_naturality_right f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs
        hperf P.unop q)
    fun p ↦ by
      ext Q
      exact pushSheafHomIsoApp_hom_naturality_left f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs
        hperf p.unop Q

/-- **`R𝓗om(Rf₁_* R𝓗om(P, Q), 𝒪_Z) ≅ R𝓗om(Rf₂_* R𝓗om(Φ_K(P), Φ_K(Q)), 𝒪_Z)`, naturally in
`P, Q ∈ Perf(Y₁)`**: the image of `pushSheafHomIso` under `R𝓗om(-, 𝒪_Z)`. -/
def dualPushSheafHomIso :
    (Perf Y₁).ι.op ⋙ dualPushSheafHom f₁ ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y₁).ι ≅
      ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K).op ⋙ dualPushSheafHom f₂ ⋙
        (Functor.whiskeringLeft _ _ _).obj ((Perf Y₁).ι ⋙ transformOver f₁ f₂ K) :=
  let φ (P Q : (Perf Y₁).FullSubcategory) :=
    pushSheafHomIsoApp f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf P Q
  let H := (AlgebraicSpace.sheafHom Z).flip.obj (IntegralTransform.structureObj Z)
  NatIso.ofComponents
    (fun Q ↦ NatIso.ofComponents (fun P ↦ H.mapIso (φ P Q.unop).symm.op) fun {P P'} p ↦ by
      refine (H.map_comp _ _).symm.trans (Eq.trans (congrArg H.map ?_) (H.map_comp _ _))
      exact congrArg Quiver.Hom.op (CommSq.vert_inv (g := φ P' Q.unop) (h := φ P Q.unop)
        ⟨pushSheafHomIsoApp_hom_naturality_left f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf
          p Q.unop⟩).w.symm)
    fun {Q Q'} q ↦ by
      ext P
      refine (H.map_comp _ _).symm.trans (Eq.trans (congrArg H.map ?_) (H.map_comp _ _))
      exact congrArg Quiver.Hom.op (CommSq.vert_inv (g := φ P Q'.unop) (h := φ P Q.unop)
        ⟨pushSheafHomIsoApp_hom_naturality_right f₁ f₂ hK hqc hqs hΦ hf₁qc hf₁qs hf₂qc hf₂qs hperf
          P q.unop⟩).w.symm

end Invariance

end DCAG.Invariance
