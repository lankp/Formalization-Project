/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Parametrized
public import Preliminaries.Categories.Adjunction.RestrictConjugate
public import Preliminaries.Categories.CommutingSquares
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctorIso
import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctor.Basic

/-!
# Relative Serre functors and the internal Hom of `D_qc`

For a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces the bifunctors
`Rf_* R𝓗om(P, Q)` and `R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)` on `Perf(Y)`, of the definition of an `f`-Serre
functor, do not depend on whether the internal Hom is that of `D(𝒪)` or that of `D_qc`.

## Main definitions

* `DCAG.Duality.qcHomFunctor`: the internal Hom of `D_qc` as a bifunctor.
* `DCAG.Duality.tensorQcRightQcHomAdj₂`: the adjunction `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` on
  `D_qc`, with parameter `E`.
* `DCAG.Duality.pushQcHom`, `DCAG.Duality.dualPushQcHom`: the two
  bifunctors on `Perf(Y)`, formed in `D_qc`.
* `DCAG.Duality.pushQcHomIso`: `Rf_* 𝐑𝓗om(P, Q) ≅ Rf_* R𝓗om(P, Q)`, naturally.
* `DCAG.Duality.dualPushQcHomIso`:
  `𝐑𝓗om(Rf_* 𝐑𝓗om(P, Q), 𝒪_X) ≅ R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)`, naturally.
* `DCAG.Duality.serreFunctorEquivQc`: an `f`-Serre functor is an autoequivalence of
  `Perf(Y)` with the bifunctorial isomorphism formed in `D_qc`.

## References

* [GL26, Lemma 2.11 (`lem:internal_hom`)]
* [GL26b, Definition 4.1 (`def:relative_serre_functor`)]
* [Stacks Project, Tag 0A8A](https://stacks.math.columbia.edu/tag/0A8A)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-! ### The internal Hom of `D_qc` as a bifunctor -/

section QcHomFunctor

variable {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)

variable (QX) in
/-- The internal Hom of `D_qc(X)` as a bifunctor `(E, G) ↦ 𝐑𝓗om(E, G)`, contravariant in `E`. -/
def qcHomFunctor :
    (Dqc X).FullSubcategoryᵒᵖ ⥤ (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  (Dqc X).ι.op ⋙ AlgebraicSpace.sheafHom X ⋙ (Functor.whiskeringLeft _ _ _).obj (Dqc X).ι ⋙
    (Functor.whiskeringRight _ _ _).obj QX

/-- The internal Hom of `D_qc(X)`, as a bifunctor, has at `E` the value `𝐑𝓗om(E, -)`. -/
@[simp] theorem qcHomFunctor_obj (E : (Dqc X).FullSubcategoryᵒᵖ) :
    (qcHomFunctor QX).obj E = qcHom adjX E.unop := rfl

/-- In the first variable, the internal Hom bifunctor of `D_qc(X)` sends a morphism `e` to the
morphism obtained by applying the coherator to the morphism which `e` induces on `R𝓗om(-, G)`. -/
@[simp] theorem qcHomFunctor_map_app {E E' : (Dqc X).FullSubcategoryᵒᵖ} (e : E ⟶ E')
    (G : (Dqc X).FullSubcategory) : ((qcHomFunctor QX).map e).app G =
      QX.map (((AlgebraicSpace.sheafHom X).map e.unop.hom.op).app G.obj) := rfl

variable (X) in
/-- The tensor product of `D_qc(X)` as a bifunctor `(E, F) ↦ F ⊗^L E`. -/
def tensorQcRightFunctor :
    (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory where
  obj E := tensorQcRight E
  map φ :=
    { app F := ObjectProperty.homMk (((tensor X).flip.map φ.hom).app F.obj)
      naturality _ _ g := ObjectProperty.hom_ext _ (((tensor X).flip.map φ.hom).naturality g.hom) }
  map_id E := by
    ext F
    exact congrArg (NatTrans.app · F.obj) ((tensor X).flip.map_id E.obj)
  map_comp φ ψ := by
    ext F
    exact congrArg (NatTrans.app · F.obj) ((tensor X).flip.map_comp φ.hom ψ.hom)

/-- The map `𝐑𝓗om(E, -) ⟶ 𝐑𝓗om(E', -)` of the bifunctor `𝐑𝓗om` at `φ : E' ⟶ E` is the conjugate of
`- ⊗^L φ` under the adjunctions `- ⊗^L E ⊣ 𝐑𝓗om(E, -)`. -/
theorem conjugateEquiv_tensorQcRightQcHomAdj {E' E : (Dqc X).FullSubcategory} (φ : E' ⟶ E) :
    conjugateEquiv (tensorQcRightQcHomAdj adjX E) (tensorQcRightQcHomAdj adjX E')
      ((tensorQcRightFunctor X).map φ) = (qcHomFunctor QX).map φ.op :=
  (Adjunction.conjugateEquiv_restrictFullyFaithful_comp (Dqc X).fullyFaithfulι adjX
    (tensorSheafHomAdj E.obj) (tensorSheafHomAdj E'.obj)
    (Functor.leftUnitor _ ≪≫ ((Dqc X).liftCompιIso _ _).symm)
    (Functor.leftUnitor _ ≪≫ ((Dqc X).liftCompιIso _ _).symm)
    ((tensor X).flip.map φ.hom) ((tensorQcRightFunctor X).map φ) fun _ ↦
      (Category.id_comp _).trans (Category.comp_id _).symm).trans
    (congrArg (fun β ↦ Functor.whiskerLeft (Dqc X).ι (Functor.whiskerRight β QX))
      (conjugateEquiv_tensorSheafHomAdj φ.hom))

/-- The adjunction `- ⊗^L E ⊣ 𝐑𝓗om(E, -)` on `D_qc(X)`, with parameter `E`. -/
def tensorQcRightQcHomAdj₂ : tensorQcRightFunctor X ⊣₂ qcHomFunctor QX where
  adj E := tensorQcRightQcHomAdj adjX E
  unit_whiskerRight_map {E' E} φ := by
    ext F : 2
    refine (unit_conjugateEquiv (tensorQcRightQcHomAdj adjX E) (tensorQcRightQcHomAdj adjX E')
      ((tensorQcRightFunctor X).map φ) F).symm.trans ?_
    rw [conjugateEquiv_tensorQcRightQcHomAdj]
    exact (NatTrans.comp_app (tensorQcRightQcHomAdj adjX E).unit (Functor.whiskerLeft
      ((tensorQcRightFunctor X).obj E) ((qcHomFunctor QX).map φ.op)) F).symm

end QcHomFunctor

variable (f : Y ⟶ X) (hf : IsQcqsHom f)
  {QY : D B S hS Y ⥤ (Dqc Y).FullSubcategory} (adjY : (Dqc Y).ι ⊣ QY)
  {QX : D B S hS X ⥤ (Dqc X).FullSubcategory} (adjX : (Dqc X).ι ⊣ QX)

/-! ### The two bifunctors on `Perf(Y)` -/

/-- The inclusion `Perf(Y) ⥤ D_qc(Y)`. -/
def perfToDqc (Y : AlgebraicSpaces B S hS) :
    (Perf Y).FullSubcategory ⥤ (Dqc Y).FullSubcategory :=
  ObjectProperty.ιOfLE fun P hP ↦ qcohDerived_of_isPerfect_derivedCategoryB Y P hP

/-- The inclusion `Perf(Y) ⥤ D_qc(Y)` does not change the underlying object of `D(𝒪_Y)`. -/
@[simp]
theorem perfToDqc_obj_obj {Y : AlgebraicSpaces B S hS} (P : (Perf Y).FullSubcategory) :
    ((perfToDqc Y).obj P).obj = P.obj := rfl

/-- The inclusion `Perf(Y) ⥤ D_qc(Y)` does not change the underlying morphism of `D(𝒪_Y)`. -/
@[simp]
theorem perfToDqc_map_hom {Y : AlgebraicSpaces B S hS} {P Q : (Perf Y).FullSubcategory}
    (φ : P ⟶ Q) : ((perfToDqc Y).map φ).hom = φ.hom := rfl

variable (QY) in
/-- The bifunctor `(P, Q) ↦ Rf_* 𝐑𝓗om(P, Q)` on `Perf(Y)` with values in `D_qc(X)`, formed with the
internal Hom of `D_qc(Y)`. -/
def pushQcHom : (Perf Y).FullSubcategoryᵒᵖ ⥤ (Perf Y).FullSubcategory ⥤ (Dqc X).FullSubcategory :=
  (perfToDqc Y).op ⋙ qcHomFunctor QY ⋙ (Functor.whiskeringLeft _ _ _).obj (perfToDqc Y) ⋙
    (Functor.whiskeringRight _ _ _).obj (pushQc f hf.qc hf.qs)

/-- Let `f` be quasi-compact and quasi-separated. The value at perfect complexes `(P, Q)` of the
bifunctor formed with the internal Hom of `D_qc(Y)` is `Rf_*` of the coherator of `R𝓗om(P, Q)`. -/
@[simp] theorem pushQcHom_obj_obj (P : (Perf Y).FullSubcategoryᵒᵖ) (Q : (Perf Y).FullSubcategory) :
    ((pushQcHom f hf QY).obj P).obj Q =
      (pushQc f hf.qc hf.qs).obj (QY.obj (sheafHomObj P.unop.obj Q.obj)) := rfl

variable (QY QX) in
/-- The bifunctor `(Q, P) ↦ 𝐑𝓗om(Rf_* 𝐑𝓗om(P, Q), 𝒪_X)` on `Perf(Y)` with values in `D_qc(X)`,
formed with the internal Homs of `D_qc(Y)` and `D_qc(X)`. -/
def dualPushQcHom :
    (Perf Y).FullSubcategoryᵒᵖ ⥤ (Perf Y).FullSubcategory ⥤ (Dqc X).FullSubcategory where
  obj Q := ((pushQcHom f hf QY).flip.obj Q.unop).rightOp ⋙
    (qcHomFunctor QX).flip.obj (IntegralTransform.structureQcObj X)
  map q := Functor.whiskerRight (NatTrans.rightOp ((pushQcHom f hf QY).flip.map q.unop))
    ((qcHomFunctor QX).flip.obj (IntegralTransform.structureQcObj X))

/-- Let `f` be quasi-compact and quasi-separated. The value at perfect complexes `(Q, P)` of the
bifunctor formed with the internal Homs of `D_qc` is the coherator of `R𝓗om(Rf_* 𝐑𝓗om(P, Q), 𝒪_X)`,
where `𝐑𝓗om` is the internal Hom of `D_qc(Y)`. -/
@[simp] theorem dualPushQcHom_obj_obj (Q : (Perf Y).FullSubcategoryᵒᵖ)
    (P : (Perf Y).FullSubcategory) :
    ((dualPushQcHom f hf QY QX).obj Q).obj P =
      QX.obj (sheafHomObj (((pushQcHom f hf QY).obj (op P)).obj Q.unop).obj
        (IntegralTransform.structureObj X)) := rfl

/-- **`Rf_* 𝐑𝓗om(P, Q) ≅ Rf_* R𝓗om(P, Q)`, naturally in `P, Q ∈ Perf(Y)`**: the left side is formed
with the internal Hom of `D_qc(Y)`, the right side with that of `D(𝒪_Y)`. -/
def pushQcHomIso :
    pushQcHom f hf QY ⋙ (Functor.whiskeringRight _ _ _).obj (Dqc X).ι ≅
      (Perf Y).ι.op ⋙ pushSheafHom f ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y).ι :=
  NatIso.ofComponents (fun P ↦ NatIso.ofComponents
      (fun Q ↦ (push f).mapIso (@asIso _ _ _ _ (adjY.counit.app (sheafHomObj P.unop.obj Q.obj))
        (isIso_counit_app_of_mem adjY (perfSheafHom P.unop Q).property)))
      fun q ↦ ((push f).map_comp _ _).symm.trans ((congrArg (push f).map
        (adjY.counit.naturality _)).trans ((push f).map_comp _ _)))
    fun p ↦ by
      ext Q
      exact ((push f).map_comp _ _).symm.trans ((congrArg (push f).map
        (adjY.counit.naturality _)).trans ((push f).map_comp _ _))

/-- The isomorphism `Rf_* 𝐑𝓗om(P, Q) ≅ Rf_* R𝓗om(P, Q)` is the pushforward of the canonical
morphism `𝐑𝓗om(P, Q) ⟶ R𝓗om(P, Q)`, the counit of the coreflection of `D(𝒪_Y)` on `D_qc(Y)`. -/
@[simp] theorem pushQcHomIso_hom_app_app (P : (Perf Y).FullSubcategoryᵒᵖ)
    (Q : (Perf Y).FullSubcategory) :
    ((pushQcHomIso f hf adjY).hom.app P).app Q =
      (push f).map (adjY.counit.app (sheafHomObj P.unop.obj Q.obj)) := rfl

include adjY in
/-- Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces.  For `P` and `Q` perfect,
`R𝓗om(Rf_* 𝐑𝓗om(P, Q), 𝒪_X)` has quasi-coherent cohomology. -/
theorem dqc_sheafHomObj_pushQcHom (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X)
    (hfp : IsProperHom f) (P Q : (Perf Y).FullSubcategory) :
    Dqc X (sheafHomObj (((pushQcHom f hf QY).obj (op P)).obj Q).obj
      (IntegralTransform.structureObj X)) := by
  have hc := derivedCategoryBMinus_derivedModulePushforward f hfp hX _
    ((isPseudoCoherent_iff_isCoherent_homology Y hY (perfSheafHom P Q)).1
      (by
        rw [perfSheafHom_obj]
        exact RingedSite.isPseudoCoherent_of_isPerfect_general
          (smallEtaleRingedSite B S hS Y.1 Y.2) (perf_sheafHomObj P.property Q.property)))
  rw [perfSheafHom_obj] at hc
  have hpc : AlgebraicSpace.IsPseudoCoherent X ((push f).obj (sheafHomObj P.obj Q.obj)) :=
    (isPseudoCoherent_iff_isCoherent_homology X hX
      ⟨_, fun i ↦ (hc.2 i).toIsQuasicoherentOnSite⟩).2 hc
  exact sheafHomObj_mem_Dqc_of_isPseudoCoherent
    (isPseudoCoherent_of_iso (eqToIso (pushSheafHom_obj_obj f (op P.obj) Q.obj).symm ≪≫
      (((pushQcHomIso f hf adjY).app (op P)).app Q).symm) hpc)
    (dplusQc_structureObj X)

/-- **`𝐑𝓗om(Rf_* 𝐑𝓗om(P, Q), 𝒪_X) ≅ R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)`, naturally in
`P, Q ∈ Perf(Y)`**, for a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces: the left side
is formed with the internal Homs of `D_qc`, the right side with those of `D(𝒪)`. -/
def dualPushQcHomIso (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X)
    (hfp : IsProperHom f) :
    dualPushQcHom f hf QY QX ⋙ (Functor.whiskeringRight _ _ _).obj (Dqc X).ι ≅
      (Perf Y).ι.op ⋙ dualPushSheafHom f ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y).ι :=
  NatIso.ofComponents (fun Q ↦ NatIso.ofComponents
      (fun P ↦ @asIso _ _ _ _ (adjX.counit.app _) (isIso_counit_app_of_mem adjX
          (dqc_sheafHomObj_pushQcHom f hf adjY hY hX hfp P Q.unop)) ≪≫
        ((AlgebraicSpace.sheafHom X).flip.obj (IntegralTransform.structureObj X)).mapIso
          (((pushQcHomIso f hf adjY).app (op P)).app Q.unop).symm.op)
      fun {P P'} p ↦ by
        have h := congrArg (fun a ↦
            ((AlgebraicSpace.sheafHom X).flip.obj (IntegralTransform.structureObj X)).map a.op)
          (NatTrans.congr_app ((pushQcHomIso f hf adjY).inv.naturality p.op) Q.unop)
        exact square_comp (adjX.counit.naturality _)
          (((Functor.map_comp _ _ _).symm.trans h.symm).trans (Functor.map_comp _ _ _)))
    fun {Q Q'} q ↦ by
      ext P
      have h := congrArg (fun a ↦
          ((AlgebraicSpace.sheafHom X).flip.obj (IntegralTransform.structureObj X)).map a.op)
        (((pushQcHomIso f hf adjY).inv.app (op P)).naturality q.unop)
      exact square_comp (adjX.counit.naturality _)
        (((Functor.map_comp _ _ _).symm.trans h.symm).trans (Functor.map_comp _ _ _))

/-! ### Relative Serre functors in `D_qc` -/

/-- Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces.  An `f`-Serre functor
([GL26b, Definition 4.1 (`def:relative_serre_functor`)]) is the same as an autoequivalence `𝕊` of
`Perf(Y)` with an isomorphism `𝐑𝓗om(Rf_* 𝐑𝓗om(P, Q), 𝒪_X) ≅ Rf_* 𝐑𝓗om(Q, 𝕊(P))` in `D_qc(X)`,
natural in `P, Q ∈ Perf(Y)`, where `𝐑𝓗om` is the internal Hom of `D_qc`.  The autoequivalence is the
same, and the two isomorphisms correspond under `pushQcHomIso` and `dualPushQcHomIso`. -/
def serreFunctorEquivQc (hY : IsNoetherianSpace Y) (hX : IsNoetherianSpace X)
    (hfp : IsProperHom f) :
    SerreFunctor f ≃ Σ 𝕊 : (Perf Y).FullSubcategory ≌ (Perf Y).FullSubcategory,
      (dualPushQcHom f hf QY QX ≅
        pushQcHom f hf QY ⋙ (Functor.whiskeringLeft _ _ _).obj 𝕊.functor) :=
  (show SerreFunctor f ≃ Σ 𝕊 : (Perf Y).FullSubcategory ≌ (Perf Y).FullSubcategory,
      ((Perf Y).ι.op ⋙ dualPushSheafHom f ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y).ι ≅
        (Perf Y).ι.op ⋙ pushSheafHom f ⋙
          (Functor.whiskeringLeft _ _ _).obj (𝕊.functor ⋙ (Perf Y).ι)) from
    { toFun s := ⟨s.equivalence, s.iso⟩
      invFun s := ⟨s.1, s.2⟩ }).trans <|
  Equiv.sigmaCongrRight fun 𝕊 ↦
    ((((Dqc X).fullyFaithfulι.whiskeringRight _).whiskeringRight _).isoEquiv
        (X := dualPushQcHom f hf QY QX)
        (Y := pushQcHom f hf QY ⋙ (Functor.whiskeringLeft _ _ _).obj 𝕊.functor) |>.trans
      (Iso.isoCongr (dualPushQcHomIso f hf adjY adjX hY hX hfp)
        (Functor.isoWhiskerRight (pushQcHomIso f hf adjY)
          ((Functor.whiskeringLeft _ _ _).obj 𝕊.functor)))).symm

/-- Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces. The correspondence between
the two descriptions of an `f`-Serre functor does not change the autoequivalence of `Perf(Y)`. -/
@[simp] theorem serreFunctorEquivQc_fst (hY : IsNoetherianSpace Y)
    (hX : IsNoetherianSpace X) (hfp : IsProperHom f) (𝕊 : SerreFunctor f) :
    (serreFunctorEquivQc f hf adjY adjX hY hX hfp 𝕊).1 = 𝕊.equivalence := rfl

/-- The isomorphism of bifunctors with values in `D(𝒪_X)` of the `f`-Serre functor given by an
autoequivalence `𝕊` and an isomorphism `e` of bifunctors with values in `D_qc(X)`. -/
theorem serreFunctorEquivQc_symm_iso (hY : IsNoetherianSpace Y)
    (hX : IsNoetherianSpace X) (hfp : IsProperHom f)
    (𝕊 : (Perf Y).FullSubcategory ≌ (Perf Y).FullSubcategory)
    (e : dualPushQcHom f hf QY QX ≅
      pushQcHom f hf QY ⋙ (Functor.whiskeringLeft _ _ _).obj 𝕊.functor) :
    ((serreFunctorEquivQc f hf adjY adjX hY hX hfp).symm ⟨𝕊, e⟩).iso =
      (dualPushQcHomIso f hf adjY adjX hY hX hfp).symm ≪≫
        Functor.isoWhiskerRight e ((Functor.whiskeringRight _ _ _).obj (Dqc X).ι) ≪≫
          Functor.isoWhiskerRight (pushQcHomIso f hf adjY)
            ((Functor.whiskeringLeft _ _ _).obj 𝕊.functor) := by
  rfl

end DCAG.Duality
