/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Currying
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTraceProper
public import Preliminaries.Categories.Adjunction.InternalHomTraceNaturality
public import TopicsForDerivedCategoriesInGeometry.Duality.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.SerreFunctor
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.TensorPerfect

/-!
# Duality for the bifunctor `Rf_* R𝓗om(P, Q)` of a proper morphism

Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces.  For perfect `P` and `Q` on
`Y` there is an isomorphism `R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X) ≅ Rf_* R𝓗om(Q, P ⊗^L f^× 𝒪_X)`, natural in
`P` and `Q`.

## Main definitions

* `DCAG.Duality.pushSheafHomTrace`: the trace map
  `Rf_* R𝓗om(E, f^× K) ⟶ R𝓗om(Rf_* E, K)`.
* `DCAG.Duality.dualPushSheafHomIsoTensor`: the isomorphism above, as an isomorphism
  of bifunctors on `Perf(Y)`.

## Main results

* `DCAG.Duality.isIso_pushSheafHomTrace`: the trace map is an isomorphism for `E`
  perfect and `K ∈ D^+_qc(X)`.

## References

* [GL26b, Lemma 4.4]
* [GL26, Lemma 5.9]
* [Stacks Project, Tag 0E57](https://stacks.math.columbia.edu/tag/0E57)
* [Stacks Project, Tag 0GG5](https://stacks.math.columbia.edu/tag/0GG5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace DCAG.Duality

open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The trace map `Rf_* R𝓗om(E, f^× K) ⟶ R𝓗om(Rf_* E, K)` for `E ∈ D_qc(Y)` and `K ∈ D_qc(X)`:
AxiomMath's `smallEtalePushforwardTrace` ([Stacks, Tag 0E57]). -/
def pushSheafHomTrace (f : Y ⟶ X) (hf : IsQcqsHom f) (E : (Dqc Y).FullSubcategory)
    (K : (Dqc X).FullSubcategory) :
    (push f).obj (sheafHomObj E.obj ((upperTimes f hf).obj K).obj) ⟶
      sheafHomObj ((push f).obj E.obj) K.obj :=
  smallEtalePushforwardTrace B.contains_terminal f hf.srcQc hf.srcQs hf.tgtQs E K

/-- The trace map is natural in `E`. -/
theorem pushSheafHomTrace_naturality (f : Y ⟶ X) (hf : IsQcqsHom f)
    {E' E : (Dqc Y).FullSubcategory} (e : E' ⟶ E) (K : (Dqc X).FullSubcategory) :
    (push f).map (((AlgebraicSpace.sheafHom Y).map e.hom.op).app ((upperTimes f hf).obj K).obj) ≫
        pushSheafHomTrace f hf E' K =
      pushSheafHomTrace f hf E K ≫ ((AlgebraicSpace.sheafHom X).map ((push f).map e.hom).op).app
        K.obj :=
  InternalHomTrace.pushforwardTrace_naturality_source (smallEtaleDerivedModuleAdjunction B S hS f)
    (smallEtaleDerivedTensor B S hS Y) (smallEtaleDerivedTensor B S hS X)
    (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedSheafHom B S hS Y)
    (smallEtaleDerivedSheafHom B S hS X) (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y)
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
    (fun u _ _ θ ↦ smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural B S hS Y _ _ u
      θ)
    (fun u _ _ θ ↦ smallEtaleDerivedTensorSheafHomAdjunction_homEquiv_symm_dinatural B S hS X _ _ u
      θ) e.hom _

/-- Let `f : Y ⟶ X` be a proper morphism of Noetherian algebraic spaces.  The trace map
`Rf_* R𝓗om(E, f^× K) ⟶ R𝓗om(Rf_* E, K)` is an isomorphism for `E` perfect and `K ∈ D^+_qc(X)`
([Stacks, Tag 0GG5]; [GL26, Lemma 5.9] for the internal Homs of `D(𝒪)`). -/
theorem isIso_pushSheafHomTrace (f : Y ⟶ X) (hf : IsQcqsHom f) (hY : IsNoetherianSpace Y)
    (hX : IsNoetherianSpace X) (hfp : IsProperHom f) (E : (Dqc Y).FullSubcategory)
    (hE : Perf Y E.obj) (K : (Dqc X).FullSubcategory) (hK : DplusQc X K.obj) :
    IsIso (pushSheafHomTrace f hf E K) :=
  isIso_smallEtalePushforwardTrace_of_isProper B.contains_terminal f hfp hY hX E.obj
    ((isPseudoCoherent_iff_isCoherent_homology B.contains_terminal Y hY E).1
      (RingedSite.isPseudoCoherent_of_isPerfect_general
        (smallEtaleRingedSite B S hS Y.1 Y.2) hE)) K.obj hK

/-- `𝒪_X ∈ D^+_qc(X)`. -/
theorem dplusQc_structureObj (X : AlgebraicSpaces B S hS) : DplusQc X
    (IntegralTransform.structureObj X) :=
  ⟨⟨0, fun _ hi ↦ DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ hi.ne'⟩,
    IntegralTransform.Dqc_structureObj X⟩

/-- `R𝓗om(P, Q)` is perfect for perfect `P` and `Q` ([Stacks, Tag 08JJ]). -/
theorem perf_sheafHomObj {P Q : D B S hS Y} (hP : Perf Y P) (hQ : Perf Y Q) :
    Perf Y (sheafHomObj P Q) :=
  RingedSite.IsPerfect.of_iso _ (RelativelyQuasiPerfect.perf_tensorObj hQ (perf_dual hP))
    ((sheafHomIsoTensorDualRight P hP).app Q).symm

/-- `R𝓗om(P, Q)` for perfect `P` and `Q`, as an object of `D_qc(Y)`. -/
def perfSheafHom (P Q : (Perf Y).FullSubcategory) : (Dqc Y).FullSubcategory :=
  ⟨sheafHomObj P.obj Q.obj, qcohDerived_of_isPerfect_derivedCategoryB Y _
    (perf_sheafHomObj P.property Q.property)⟩

/-- The object of `D(𝒪_Y)` underlying `perfSheafHom P Q` is `R𝓗om(P, Q)`. -/
@[simp]
theorem perfSheafHom_obj (P Q : (Perf Y).FullSubcategory) :
    (perfSheafHom P Q).obj = sheafHomObj P.obj Q.obj := rfl

variable (f : Y ⟶ X) (hf : IsQcqsHom f) (hY : IsNoetherianSpace Y)
  (hX : IsNoetherianSpace X) (hfp : IsProperHom f)

/-- The relative dualizing complex `f^× 𝒪_X` of a quasi-compact quasi-separated morphism.  An
abbreviation: it is the underlying object of `f^× 𝒪_X`, and the adjunction `Rf_* ⊣ f^×` applies to
morphisms to it. -/
abbrev upperTimesStructure : D B S hS Y :=
  ((upperTimes f hf).obj (IntegralTransform.structureQcObj X)).obj

/-- `f^× 𝒪_X` has quasi-coherent cohomology. -/
theorem dqc_upperTimesStructure : Dqc Y (upperTimesStructure f hf) :=
  ((upperTimes f hf).obj (IntegralTransform.structureQcObj X)).property

/-- For `f : Y ⟶ X` a proper morphism of Noetherian algebraic spaces and `P`, `Q` perfect, the trace
map as an isomorphism `Rf_* R𝓗om(R𝓗om(P, Q), f^× 𝒪_X) ≅ R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)`. -/
def pushSheafHomTraceIso (P Q : (Perf Y).FullSubcategory) :
    (push f).obj (sheafHomObj (sheafHomObj P.obj Q.obj) (upperTimesStructure f hf)) ≅
      sheafHomObj ((push f).obj (sheafHomObj P.obj Q.obj)) (IntegralTransform.structureObj X) :=
  @asIso _ _ _ _ (pushSheafHomTrace f hf (perfSheafHom P Q) (IntegralTransform.structureQcObj X))
    (isIso_pushSheafHomTrace f hf hY hX hfp _ (perf_sheafHomObj P.property Q.property) _
      (dplusQc_structureObj X))

/-- `pushSheafHomTraceIso` is natural in `R𝓗om(P, Q)`. -/
theorem pushSheafHomTraceIso_inv_naturality {P P' Q Q' : (Perf Y).FullSubcategory}
    (e : sheafHomObj P'.obj Q'.obj ⟶ sheafHomObj P.obj Q.obj) :
    ((AlgebraicSpace.sheafHom X).map ((push f).map e).op).app (IntegralTransform.structureObj X) ≫
        (pushSheafHomTraceIso f hf hY hX hfp P' Q').inv =
      (pushSheafHomTraceIso f hf hY hX hfp P Q).inv ≫
        (push f).map (((AlgebraicSpace.sheafHom Y).map e.op).app (upperTimesStructure f hf)) :=
  (CommSq.vert_inv (g := pushSheafHomTraceIso f hf hY hX hfp P Q)
    (h := pushSheafHomTraceIso f hf hY hX hfp P' Q')
    ⟨pushSheafHomTrace_naturality f hf (E' := perfSheafHom P' Q') (E := perfSheafHom P Q)
      (ObjectProperty.homMk e) (IntegralTransform.structureQcObj X)⟩).w

/-- `R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X) ≅ Rf_* R𝓗om(Q, P ⊗^L f^× 𝒪_X)` for `f : Y ⟶ X` a proper morphism
of Noetherian algebraic spaces and `P`, `Q` perfect: the composite of the inverse of the trace map
([GL26, Lemma 5.9]; [Stacks, Tag 0GG5]) and of `Rf_*` of `sheafHomSheafHomIso`
([Stacks, Tags 08J9 and 08JJ]). -/
def dualPushSheafHomIsoTensorApp (P Q : (Perf Y).FullSubcategory) :
    sheafHomObj ((push f).obj (sheafHomObj P.obj Q.obj)) (IntegralTransform.structureObj X) ≅
      (push f).obj (sheafHomObj Q.obj (tensorObj P.obj (upperTimesStructure f hf))) :=
  (pushSheafHomTraceIso f hf hY hX hfp P Q).symm ≪≫
    (push f).mapIso (sheafHomSheafHomIsoApp P.obj Q.obj (upperTimesStructure f hf) P.property)

/-- `dualPushSheafHomIsoTensorApp` is natural in `Q`. -/
theorem dualPushSheafHomIsoTensorApp_naturality_right (P : (Perf Y).FullSubcategory)
    {Q' Q : (Perf Y).FullSubcategory} (q : Q' ⟶ Q) :
    ((AlgebraicSpace.sheafHom X).map
      ((push f).map (((AlgebraicSpace.sheafHom Y).obj (op P.obj)).map q.hom)).op).app
          (IntegralTransform.structureObj X) ≫
        (dualPushSheafHomIsoTensorApp f hf hY hX hfp P Q').hom =
      (dualPushSheafHomIsoTensorApp f hf hY hX hfp P Q).hom ≫
        (push f).map (((AlgebraicSpace.sheafHom Y).map q.hom.op).app
          (tensorObj P.obj (upperTimesStructure f hf))) := by
  simp only [dualPushSheafHomIsoTensorApp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← Category.assoc, pushSheafHomTraceIso_inv_naturality, Category.assoc, ← Functor.map_comp,
    sheafHomSheafHomIsoApp_hom_naturality_right, Functor.map_comp]

/-- `dualPushSheafHomIsoTensorApp` is natural in `P`. -/
theorem dualPushSheafHomIsoTensorApp_naturality_left {P P' : (Perf Y).FullSubcategory}
    (p : P ⟶ P') (Q : (Perf Y).FullSubcategory) :
    ((AlgebraicSpace.sheafHom X).map
      ((push f).map (((AlgebraicSpace.sheafHom Y).map p.hom.op).app Q.obj)).op).app
          (IntegralTransform.structureObj X) ≫
        (dualPushSheafHomIsoTensorApp f hf hY hX hfp P' Q).hom =
      (dualPushSheafHomIsoTensorApp f hf hY hX hfp P Q).hom ≫
        (push f).map (((AlgebraicSpace.sheafHom Y).obj (op Q.obj)).map
          (((tensor Y).map p.hom).app (upperTimesStructure f hf))) := by
  simp only [dualPushSheafHomIsoTensorApp, Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom,
    Category.assoc]
  rw [← Category.assoc, pushSheafHomTraceIso_inv_naturality, Category.assoc, ← Functor.map_comp,
    sheafHomSheafHomIsoApp_hom_naturality_left P.property P'.property, Functor.map_comp]

/-- **`R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X) ≅ Rf_* R𝓗om(Q, P ⊗^L f^× 𝒪_X)`, naturally in `P, Q ∈ Perf(Y)`**,
for a proper morphism `f : Y ⟶ X` of Noetherian algebraic spaces. -/
def dualPushSheafHomIsoTensor :
    (Perf Y).ι.op ⋙ dualPushSheafHom f ⋙ (Functor.whiskeringLeft _ _ _).obj (Perf Y).ι ≅
      (Perf Y).ι.op ⋙ pushSheafHom f ⋙ (Functor.whiskeringLeft _ _ _).obj
        ((Perf Y).ι ⋙ (tensor Y).flip.obj (upperTimesStructure f hf)) :=
  NatIso.ofComponents
    (fun Q ↦ NatIso.ofComponents (fun P ↦ dualPushSheafHomIsoTensorApp f hf hY hX hfp P Q.unop)
      fun p ↦ dualPushSheafHomIsoTensorApp_naturality_left f hf hY hX hfp p Q.unop)
    fun q ↦ by
      ext P
      exact dualPushSheafHomIsoTensorApp_naturality_right f hf hY hX hfp P q.unop

end DCAG.Duality
