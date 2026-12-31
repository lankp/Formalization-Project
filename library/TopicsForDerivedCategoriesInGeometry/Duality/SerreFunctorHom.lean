/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Characterizations
public import Preliminaries.Categories.Adjunction.InternalHomTrace
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctorIso
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# Morphisms into the value of a relative Serre functor

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces and `𝕊` an `f`-Serre functor.
For `P, Q ∈ Perf(Y)` there are bijections `Hom(Q, 𝕊(P)) ≅ Hom(Q, P ⊗^L f^× 𝒪_X)`, natural in `Q`.

## Main definitions

* `DCAG.Duality.homEquivSheafHom`: `Hom(Q, M) ≃ Hom(𝒪, R𝓗om(Q, M))`.
* `DCAG.Duality.homEquivPushSheafHom`: `Hom(Q, M) ≃ Hom(𝒪_X, Rf_* R𝓗om(Q, M))`.
* `DCAG.Duality.SerreFunctor.homEquiv`: `Hom(Q, 𝕊(P)) ≃ Hom(Q, P ⊗^L f^× 𝒪_X)`.

## References

* [GL26b, Lemma 4.4]
* [Stacks Project, Tag 001P](https://stacks.math.columbia.edu/tag/001P)
* [Stacks Project, Tag 08J7](https://stacks.math.columbia.edu/tag/08J7)
* [Stacks Project, Tag 09IY](https://stacks.math.columbia.edu/tag/09IY)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

namespace DCAG.Duality

open DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- `Hom(Q, M) ≃ Hom(𝒪_X, R𝓗om(Q, M))`: the adjunction `- ⊗^L Q ⊣ R𝓗om(Q, -)` at `𝒪_X`
([Stacks, Tag 08J7]). -/
def homEquivSheafHom (Q M : D B S hS X) :
    (Q ⟶ M) ≃ (IntegralTransform.structureObj X ⟶ sheafHomObj Q M) :=
  ((IntegralTransform.tensorLeftUnitor X).app Q).symm.homFromEquiv.trans
    ((tensorSheafHomAdj Q).homEquiv (IntegralTransform.structureObj X) M)

/-- `homEquivSheafHom` is natural in `M`. -/
theorem homEquivSheafHom_comp (Q : D B S hS X) {M M' : D B S hS X} (g : Q ⟶ M) (m : M ⟶ M') :
    homEquivSheafHom Q M' (g ≫ m) =
      homEquivSheafHom Q M g ≫ ((AlgebraicSpace.sheafHom X).obj (op Q)).map m := by
  simp only [homEquivSheafHom, Equiv.trans_apply]
  rw [← Adjunction.homEquiv_naturality_right]
  simp

/-- `homEquivSheafHom` is natural in `Q`. -/
theorem homEquivSheafHom_precomp {Q' Q : D B S hS X} (q : Q' ⟶ Q) (M : D B S hS X) (g : Q ⟶ M) :
    homEquivSheafHom Q' M (q ≫ g) =
      homEquivSheafHom Q M g ≫ ((AlgebraicSpace.sheafHom X).map q.op).app M := by
  apply ((tensorSheafHomAdj Q').homEquiv _ _).symm.injective
  have h := smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural B S hS X
    (IntegralTransform.structureObj X) M q (homEquivSheafHom Q M g)
  rw [← tensorSheafHomAdj_eq, ← tensorSheafHomAdj_eq] at h
  refine Eq.trans ?_ h.symm
  have hn := (IntegralTransform.tensorLeftUnitor X).hom.naturality q
  simp only [homEquivSheafHom, Equiv.trans_apply, Equiv.symm_apply_apply, tensorSheafHomAdj_eq]
  simp

/-- The inverse of `homEquivSheafHom` is natural in `Q`. -/
theorem homEquivSheafHom_symm_comp {Q' Q : D B S hS X} (q : Q' ⟶ Q) (M : D B S hS X)
    (g : IntegralTransform.structureObj X ⟶ sheafHomObj Q M) :
    (homEquivSheafHom Q' M).symm (g ≫ ((AlgebraicSpace.sheafHom X).map q.op).app M) =
      q ≫ (homEquivSheafHom Q M).symm g := by
  rw [Equiv.symm_apply_eq, homEquivSheafHom_precomp, Equiv.apply_symm_apply]

/-- `Hom(Q, M) ≃ Hom(𝒪_X, Rf_* R𝓗om(Q, M))` for `f : Y ⟶ X`: the composite of
`homEquivSheafHom`, of `Lf^* 𝒪_X ≅ 𝒪_Y` and of the adjunction `Lf^* ⊣ Rf_*`. -/
def homEquivPushSheafHom (f : Y ⟶ X) (Q M : D B S hS Y) :
    (Q ⟶ M) ≃ (IntegralTransform.structureObj X ⟶ (push f).obj (sheafHomObj Q M)) :=
  (homEquivSheafHom Q M).trans
    ((smallEtaleDerivedPullbackUnitIso B S hS f).symm.homFromEquiv.trans
      ((pullPushAdj f).homEquiv (IntegralTransform.structureObj X) (sheafHomObj Q M)))

/-- `homEquivPushSheafHom` is natural in `Q`. -/
theorem homEquivPushSheafHom_precomp (f : Y ⟶ X) {Q' Q : D B S hS Y} (q : Q' ⟶ Q)
    (M : D B S hS Y) (g : Q ⟶ M) :
    homEquivPushSheafHom f Q' M (q ≫ g) =
      homEquivPushSheafHom f Q M g ≫
        (push f).map (((AlgebraicSpace.sheafHom Y).map q.op).app M) := by
  refine (congrArg (fun h ↦ (pullPushAdj f).homEquiv _ _
    ((smallEtaleDerivedPullbackUnitIso B S hS f).hom ≫ h))
    (homEquivSheafHom_precomp q M g)).trans ?_
  exact (congrArg _ (Category.assoc _ _ _).symm).trans
    ((pullPushAdj f).homEquiv_naturality_right _ _)

section Duality

/-- `Hom(Rf_* E, 𝒪_X) ≃ Hom(E, f^× 𝒪_X)` for `E ∈ D_qc(Y)`: the adjunction `Rf_* ⊣ f^×`, read in
`D(Y)` and `D(X)`. -/
def homEquivUpperTimesStructure (f : Y ⟶ X) (hf : IsQcqsHom f)
    (E : (Dqc Y).FullSubcategory) :
    ((push f).obj E.obj ⟶ IntegralTransform.structureObj X) ≃ (E.obj ⟶ upperTimesStructure f hf) :=
  ((Dqc X).fullyFaithfulι.homEquiv (X := (pushQc f hf.qc hf.qs).obj E)
      (Y := IntegralTransform.structureQcObj X)).symm.trans
    (((upperTimesAdj f hf).homEquiv E (IntegralTransform.structureQcObj X)).trans
      (Dqc Y).fullyFaithfulι.homEquiv)

/-- `homEquivUpperTimesStructure` is natural in `E`. -/
theorem homEquivUpperTimesStructure_precomp (f : Y ⟶ X) (hf : IsQcqsHom f)
    {E' E : (Dqc Y).FullSubcategory} (e : E'.obj ⟶ E.obj)
    (g : (push f).obj E.obj ⟶ IntegralTransform.structureObj X) :
    homEquivUpperTimesStructure f hf E' ((push f).map e ≫ g) =
      e ≫ homEquivUpperTimesStructure f hf E g :=
  congrArg (fun x ↦ x.hom) ((upperTimesAdj f hf).homEquiv_naturality_left
    (ObjectProperty.homMk e) (ObjectProperty.homMk g :
      (pushQc f hf.qc hf.qs).obj E ⟶ IntegralTransform.structureQcObj X))

/-- `Hom(R𝓗om(P, Q), M) ≃ Hom(Q, P ⊗^L M)` for `P` perfect: `sheafHomSheafHomIso` on morphisms out
of `𝒪`. -/
def homEquivSheafHomTensor (P Q M : D B S hS Y) (hP : Perf Y P) :
    (sheafHomObj P Q ⟶ M) ≃ (Q ⟶ tensorObj P M) :=
  (homEquivSheafHom _ _).trans
    ((sheafHomSheafHomIsoApp P Q M hP).homToEquiv.trans (homEquivSheafHom _ _).symm)

/-- The value of `homEquivSheafHomTensor` at a morphism. -/
theorem homEquivSheafHomTensor_apply (P Q M : D B S hS Y) (hP : Perf Y P)
    (g : sheafHomObj P Q ⟶ M) :
    homEquivSheafHomTensor P Q M hP g = (homEquivSheafHom Q (tensorObj P M)).symm
      (homEquivSheafHom (sheafHomObj P Q) M g ≫ (sheafHomSheafHomIsoApp P Q M hP).hom) :=
  rfl

/-- `homEquivSheafHomTensor` is natural in `Q`. -/
theorem homEquivSheafHomTensor_precomp (P : D B S hS Y) {Q' Q : D B S hS Y} (q : Q' ⟶ Q)
    (M : D B S hS Y) (hP : Perf Y P) (g : sheafHomObj P Q ⟶ M) :
    homEquivSheafHomTensor P Q' M hP (((AlgebraicSpace.sheafHom Y).obj (op P)).map q ≫ g) =
      q ≫ homEquivSheafHomTensor P Q M hP g := by
  rw [homEquivSheafHomTensor_apply, homEquivSheafHomTensor_apply, homEquivSheafHom_precomp,
    Category.assoc, sheafHomSheafHomIsoApp_hom_naturality_right, ← Category.assoc,
    homEquivSheafHom_symm_comp]

namespace SerreFunctor

variable {f : Y ⟶ X} (𝕊 : SerreFunctor f) (hf : IsQcqsHom f)

/-- **`Hom(Q, 𝕊(P)) ≃ Hom(Q, P ⊗^L f^× 𝒪_X)`** for an `f`-Serre functor `𝕊` and `P, Q ∈ Perf(Y)`:
the composite of `Hom(Q, 𝕊(P)) ≃ Hom(𝒪_X, Rf_* R𝓗om(Q, 𝕊(P)))`, of the isomorphism of `𝕊`, of
`Hom(𝒪_X, R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)) ≃ Hom(Rf_* R𝓗om(P, Q), 𝒪_X)`, of the adjunction
`Rf_* ⊣ f^×` and of `Hom(R𝓗om(P, Q), f^× 𝒪_X) ≃ Hom(Q, P ⊗^L f^× 𝒪_X)`. -/
def homEquiv (P Q : (Perf Y).FullSubcategory) :
    (Q.obj ⟶ (𝕊.equivalence.functor.obj P).obj) ≃
      (Q.obj ⟶ tensorObj P.obj (upperTimesStructure f hf)) :=
  (homEquivPushSheafHom f _ _).trans <|
    (𝕊.isoApp P Q).symm.homToEquiv.trans <|
      (homEquivSheafHom _ _).symm.trans <|
        (homEquivUpperTimesStructure f hf (perfSheafHom P Q)).trans <|
          homEquivSheafHomTensor P.obj Q.obj _ P.property

/-- The isomorphism of an `f`-Serre functor is natural in `Q`. -/
theorem isoApp_inv_naturality (P : (Perf Y).FullSubcategory) {Q' Q : (Perf Y).FullSubcategory}
    (q : Q' ⟶ Q) :
    (push f).map (((AlgebraicSpace.sheafHom Y).map q.hom.op).app (𝕊.equivalence.functor.obj P).obj)
      ≫
        (𝕊.isoApp P Q').inv =
      (𝕊.isoApp P Q).inv ≫ ((AlgebraicSpace.sheafHom X).map ((push f).map
        (((AlgebraicSpace.sheafHom Y).obj (op P.obj)).map q.hom)).op).app
          (IntegralTransform.structureObj X) :=
  NatTrans.congr_app (𝕊.iso.inv.naturality q.op) P

/-- `SerreFunctor.homEquiv` is natural in `Q`. -/
theorem homEquiv_precomp (P : (Perf Y).FullSubcategory) {Q' Q : (Perf Y).FullSubcategory}
    (q : Q' ⟶ Q) (g : Q.obj ⟶ (𝕊.equivalence.functor.obj P).obj) :
    𝕊.homEquiv hf P Q' (q.hom ≫ g) = q.hom ≫ 𝕊.homEquiv hf P Q g := by
  have h : homEquivPushSheafHom f _ _ (q.hom ≫ g) ≫ (𝕊.isoApp P Q').inv =
      (homEquivPushSheafHom f _ _ g ≫ (𝕊.isoApp P Q).inv) ≫
        ((AlgebraicSpace.sheafHom X).map ((push f).map
        (((AlgebraicSpace.sheafHom Y).obj (op P.obj)).map q.hom)).op).app
          (IntegralTransform.structureObj X) := by
    rw [homEquivPushSheafHom_precomp, Category.assoc, 𝕊.isoApp_inv_naturality, Category.assoc]
  refine (congrArg (fun h ↦ homEquivSheafHomTensor P.obj Q'.obj _ P.property
    (homEquivUpperTimesStructure f hf (perfSheafHom P Q') h))
    ((congrArg (homEquivSheafHom _ _).symm h).trans (homEquivSheafHom_symm_comp _ _ _))).trans ?_
  refine (congrArg (homEquivSheafHomTensor P.obj Q'.obj _ P.property)
    (homEquivUpperTimesStructure_precomp f hf (E' := perfSheafHom P Q') (E := perfSheafHom P Q)
      _ _)).trans ?_
  exact homEquivSheafHomTensor_precomp _ _ _ _ _

end SerreFunctor

end Duality

end DCAG.Duality
