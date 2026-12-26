/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Conservative.Flat
import FourierMukai.AlgebraicSpace.Conservative.QuasiAffine
import FourierMukai.AlgebraicSpace.Points.QuasiAffine
import FourierMukai.Duality.FlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.AbsolutelyQuasiSeparatedAffine
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.FlatIsomorphismLocusOnBase

/-!
# Detecting objects on a fiber product by pushing forward internal Homs

Let `W = X ×_Z Y` be a fiber product of quasi-compact quasi-separated algebraic spaces with
projections `u : W ⟶ X` and `f : W ⟶ Y`.  An object `E ∈ D_qc(W)` is zero as soon as
`Rf_*𝐑𝓗om(Lu^*C, E) = 0` for the members `C` of a set of compact generators of `D_qc(X)`.

## Main results

* `isZero_iff_isZero_push_sheafHomObj_pull`: the criterion for objects ([Nee23, Lemma 5.9 (ii)]).
* `isIso_iff_isIso_push_sheafHom_pull_map`: the criterion for morphisms ([Nee23, Lemma 5.9 (i)]).

## References

* [Nee23], Lemma 5.9.

## Tags

internal hom, derived pushforward, compact generator, fiber product, algebraic space
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite
  AlgebraicGeometry AlgebraicGeometry.Space

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace


universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian SmallEtale.instHasSheafify
  SmallEtale.instWEqualsLocallyBijective
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- If `Rf_*𝐑𝓗om(A, E) = 0`, there are no non-zero maps `A⟦a⟧ ⟶ E`. -/
theorem subsingleton_hom_of_isZero_push_sheafHomObj {W Y : AlgebraicSpaces B S hS} (f : W ⟶ Y)
    (A E : D B S hS W) (h : IsZero ((push f).obj (sheafHomObj A E))) (a : ℤ) :
    Subsingleton (A⟦a⟧ ⟶ E) :=
  let adj := (smallEtaleDerivedModuleAdjunction B S hS f).comp
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS W A)
  have : Subsingleton ((structureDerived Y)⟦a⟧ ⟶ (push f).obj (sheafHomObj A E)) :=
    ⟨fun _ _ ↦ h.eq_of_tgt _ _⟩
  ((pullbackStructureShiftTensorIso f A a).homCongr (Iso.refl E)).symm.subsingleton_congr.2
    ((adj.homEquiv _ E).subsingleton_congr.2 this)

/-- **Flat base change for `Rf_*𝐑𝓗om(A, E)`**: for `t` flat and `A` perfect, the vanishing of
`Rf_*𝐑𝓗om(A, E)` passes to the base change along `t`. -/
theorem isZero_push_sheafHomObj_pull {W Y W' Y' : AlgebraicSpaces B S hS} {f : W ⟶ Y} {t : Y' ⟶ Y}
    {t' : W' ⟶ W} {f' : W' ⟶ Y'} (sq : IsPullback t' f' f t) (hf : IsQuasiCompact B S hS f.hom)
    (hf' : IsQuasiSeparated B S hS f.hom) (ht : IsFlat B S hS t.hom) (A E : D B S hS W)
    (hA : AlgebraicSpace.Perf W A) (hE : AlgebraicSpace.Dqc W E)
    (h : IsZero ((push f).obj (sheafHomObj A E))) :
    IsZero ((push f').obj (sheafHomObj ((pull t').obj A) ((pull t').obj E))) := by
  have h₁ := isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f t f' t' sq hf hf'
    (torIndependent_of_isFlat f ht) _ (sheafHomObj_mem_Dqc_of_perfect hA hE)
  have h₂ := isIso_smallEtaleDerivedPullbackSheafHomMap_of_isPerfect t' A hA E
  exact (((pull t).map_isZero h).of_iso (@asIso _ _ _ _ _ h₁).symm).of_iso
    ((push f').mapIso (@asIso _ _ _ _ _ h₂).symm)

variable (hZ : B.Contains (⊤_ Scheme.{u})) {W X Y Z : AlgebraicSpaces B S hS} {u : W ⟶ X}
  {f : W ⟶ Y} {g : X ⟶ Z} {v : Y ⟶ Z} (sq : IsPullback u f g v) (hg : IsQcqsHom hZ g)
  (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsAbsolutelyQuasiSeparated B S hS hZ Y.1)
  (P : ObjectProperty (Space.QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2))
  (hP : P.IsWeakTriangulatedGenerator)
  (hPc : ∀ C, P C → AlgebraicSpace.Perf X C.obj)

include sq hg hYqc hYqs hP

/-- [Nee23, Lemma 5.9 (ii)] when `v` is quasi-affine. -/
theorem isZero_of_isZero_push_sheafHomObj_pull_of_isQuasiAffineHom
    (hv : AlgebraicSpace.IsQuasiAffineHom v)
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)
    (h : ∀ C, P C → IsZero ((push f).obj (sheafHomObj ((pull u).obj C.obj) E.obj))) :
    IsZero E.obj := by
  have hf := isQcqsHom_of_isPullback sq hg hYqc hYqs
  have huqa : AlgebraicSpace.IsQuasiAffineHom u :=
    AlgebraicGeometry.Space.IsQuasiAffineHom.of_isPullback
      (AlgebraicSpaces.isPullback_hom B S hS sq).flip
      hv
  have huqc : IsQuasiCompact B S hS u.hom :=
    isQuasiCompact_of_isQuasiCompactSpace B S hS hZ X.2 hg.srcQs hf.srcQc u.hom
  have huqs : IsQuasiSeparated B S hS u.hom :=
    isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS hZ W.2 hf.srcQs u.hom
  refine FourierMukai.AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom hZ u huqa hf.srcQc
    hf.srcQs
    hg.srcQs E.obj E.property ((QcohDerived B S hS X).ι.map_isZero (X := (pushQc u huqc huqs).obj E)
      (hP _ fun C' φ hC' ↦ ?_))
  obtain ⟨C, a, e, hC⟩ := hC'
  have := subsingleton_hom_of_isZero_push_sheafHomObj f _ E.obj (h C hC) a
  let e' : (pull u).obj C'.obj ≅ ((pull u).obj C.obj)⟦a⟧ :=
    (pull u).mapIso ((QcohDerived B S hS X).ι.mapIso e ≪≫
      ((QcohDerived B S hS X).ι.commShiftIso a).app C) ≪≫ ((pull u).commShiftIso a).app C.obj
  have : Subsingleton ((quasicoherentDerivedModulePullback u).obj C' ⟶ E) :=
    ⟨fun α β ↦ ObjectProperty.hom_ext _ ((cancel_epi e'.inv).1 (Subsingleton.elim _ _))⟩
  exact ((quasicoherentDerivedModuleAdjunction B S hS u huqc huqs).homEquiv C' E).symm.injective
    (Subsingleton.elim _ _)

include hPc

/-- Let `W = X ×_Z Y` be a fiber product of quasi-compact quasi-separated algebraic spaces and `P`
a set of perfect generators of `D_qc(X)`.  An object `E ∈ D_qc(W)` with
`Rf_*𝐑𝓗om(Lu^*C, E) = 0` for every `C ∈ P` is zero. -/
theorem isZero_of_isZero_push_sheafHomObj_pull
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2)
    (h : ∀ C, P C → IsZero ((push f).obj (sheafHomObj ((pull u).obj C.obj) E.obj))) :
    IsZero E.obj := by
  have hf := isQcqsHom_of_isPullback sq hg hYqc hYqs
  obtain ⟨V, c, htaff, hcs, hce⟩ :=
    (isQuasiCompactSpace_iff_exists_affine_etale_surjective_cover B S hS Y.1 Y.2).1 hYqc
  let U : SmallEtale B S hS Y.1 := ⟨CostructuredArrow.mk c, presheaf_etale_of_isEtale B S hS hce⟩
  have htsurj : IsSurjective B S hS U.1.hom := isSurjective_of_presheafSurjective B S hS c hcs
  let t := chartToSpace B S hS Y U
  have htf : IsFlat B S hS t.hom := isFlat_of_isEtale B S hS (isEtale_chartToSpace B S hS Y U)
  have hY'qc : IsQuasiCompactSpace B S hS (chartSpace B S hS Y U).1 :=
    isQuasiCompactSpace_yoneda_of_isAffine B S hS _ htaff
  have hY'qs : IsAbsolutelyQuasiSeparated B S hS hZ (chartSpace B S hS Y U).1 :=
    isAbsolutelyQuasiSeparated_yoneda_of_isAffine B S hS hZ _ htaff
  have hqa : AlgebraicSpace.IsQuasiAffineHom (t ≫ v) :=
    AlgebraicSpace.isQuasiAffineHom_of_isQuasiAffine hZ hg.tgtQs U.1.left
      (have : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left) := htaff; inferInstance) (t ≫ v)
  have sqt := IsPullback.of_hasPullback f t
  let t' := pullback.fst f t
  refine FourierMukai.AlgebraicSpace.isZero_of_isZero_pull_of_isFlat_of_isSurjective t'
    (isFlat_of_isPullback_of_isAlgebraicSpace B S hS (AlgebraicSpaces.isPullback_hom B S hS sqt)
      (chartSpace B S hS Y U).2 Y.2 htf) (isSurjective_of_isPullback B S hS sqt.flip htsurj)
    E.obj E.property (isZero_of_isZero_push_sheafHomObj_pull_of_isQuasiAffineHom hZ
      (sqt.paste_horiz sq) hg hY'qc hY'qs P hP hqa ((pullQc t').obj E) fun C hC ↦ ?_)
  exact (isZero_push_sheafHomObj_pull sqt hf.qc hf.qs htf _ E.obj
    (isPerfect_smallEtaleDerivedModulePullback u C.obj (hPc C hC)) E.property (h C hC)).of_iso
      ((push _).mapIso (((AlgebraicSpace.sheafHom _).mapIso
        ((smallEtaleDerivedModulePullbackCompIso B S hS t' u).app C.obj).op).app _))

omit sq hg hYqc hYqs hP hPc in
/-- `Rf_*𝐑𝓗om(A, E)` is zero if `E` is. -/
theorem isZero_push_sheafHomObj (A : D B S hS W) {E : D B S hS W} (hE : IsZero E) :
    IsZero ((push f).obj (sheafHomObj A E)) :=
  (push f).map_isZero ((IsZero.iff_id_eq_zero _).2
    (((smallEtaleDerivedTensorSheafHomAdjunction B S hS W A).homEquiv _ E).symm.injective
      (hE.eq_of_tgt _ _)))

/-- **Lemma 5.9** (ii): let `W = X ×_Z Y` be a fiber product of quasi-compact quasi-separated
algebraic spaces, with projections `u : W ⟶ X` and `f : W ⟶ Y`, and `P` a set of perfect generators
of `D_qc(X)`.  An object `E ∈ D_qc(W)` is zero if and only if `Rf_*𝐑𝓗om(Lu^*C, E) = 0` for every
`C ∈ P`.

Source statement: Let `S` be a set of compact generators in `D_qc(X)`. (ii) An object `E ∈ D_qc(W)`
vanishes if and only if, for every compact object `C ∈ S`, the functor `f_* Hom(u^* C, -)` takes `E`
to zero.

The compact objects of `D_qc(X)` are the perfect ones; `P` generates `D_qc(X)` if an object without
non-zero morphisms from the shifts of the objects of `P` is zero. -/
@[paper Nee23 "5.9" "(ii), algebraic spaces"]
theorem isZero_iff_isZero_push_sheafHomObj_pull
    (E : Space.QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2) :
    IsZero E.obj ↔ ∀ C, P C → IsZero ((push f).obj (sheafHomObj ((pull u).obj C.obj) E.obj)) :=
  ⟨fun h _ _ ↦ isZero_push_sheafHomObj _ h,
    isZero_of_isZero_push_sheafHomObj_pull hZ sq hg hYqc hYqs P hP hPc E⟩

/-- Let `W = X ×_Z Y` be a fiber product of quasi-compact quasi-separated algebraic spaces and `P`
a set of perfect generators of `D_qc(X)`.  A morphism `φ` of `D_qc(W)` is an isomorphism if
`Rf_*𝐑𝓗om(Lu^*C, φ)` is one for every `C ∈ P`. -/
theorem isIso_of_isIso_push_sheafHom_pull_map
    {E E' : Space.QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2}
    (φ : E ⟶ E')
    (h : ∀ C, P C → IsIso ((push f).map
      (((AlgebraicSpace.sheafHom W).obj (op ((pull u).obj C.obj))).map φ.hom))) : IsIso φ := by
  obtain ⟨G, α, β, hT⟩ := Pretriangulated.distinguished_cocone_triangle φ
  have hG : IsZero G.obj := by
    refine isZero_of_isZero_push_sheafHomObj_pull hZ sq hg hYqc hYqs P hP hPc G fun C hC ↦ ?_
    let adj := smallEtaleDerivedTensorSheafHomAdjunction B S hS W ((pull u).obj C.obj)
    let : ((smallEtaleDerivedTensor B S hS W).flip.obj ((pull u).obj C.obj)).CommShift ℤ :=
      (smallEtaleDerivedTensorProduct B S hS W).commShift_left _
    have : ((smallEtaleDerivedTensor B S hS W).flip.obj ((pull u).obj C.obj)).IsTriangulated :=
      (smallEtaleDerivedTensorProduct B S hS W).exact_left _
    let := adj.rightAdjointCommShift ℤ
    have := adj.commShift_of_leftAdjoint ℤ
    have := adj.isTriangulated_rightAdjoint
    exact (Triangle.isZero₃_iff_isIso₁ _ ((push f).map_distinguished _
      (((AlgebraicSpace.sheafHom W).obj (op ((pull u).obj C.obj))).map_distinguished _
        ((QcohDerived B S hS W).ι.map_distinguished _ hT)))).2 (h C hC)
  exact (Triangle.isZero₃_iff_isIso₁ _ hT).1 ((isZero_iff_isZero_obj G).2 hG)

/-- **Lemma 5.9** (i): let `W = X ×_Z Y` be a fiber product of quasi-compact quasi-separated
algebraic spaces, with projections `u : W ⟶ X` and `f : W ⟶ Y`, and `P` a set of perfect generators
of `D_qc(X)`.  A morphism `φ` of `D_qc(W)` is an isomorphism if and only if `Rf_*𝐑𝓗om(Lu^*C, φ)` is
one for every `C ∈ P`.

Source statement: Let `S` be a set of compact generators in `D_qc(X)`. (i) A morphism
`φ : E ⟶ E'` in `D_qc(W)` is an isomorphism if and only if, for all compact objects `C ∈ S`, the
functor `f_* Hom(u^* C, -)` takes `φ` to an isomorphism.

The compact objects of `D_qc(X)` are the perfect ones; `P` generates `D_qc(X)` if an object without
non-zero morphisms from the shifts of the objects of `P` is zero. -/
@[paper Nee23 "5.9" "(i), algebraic spaces"]
theorem isIso_iff_isIso_push_sheafHom_pull_map
    {E E' : Space.QuasicoherentDerivedCategory.{u, u} B S hS W.1 W.2} (φ : E ⟶ E') :
    IsIso φ ↔ ∀ C, P C → IsIso ((push f).map
      (((AlgebraicSpace.sheafHom W).obj (op ((pull u).obj C.obj))).map φ.hom)) :=
  ⟨fun _ C _ ↦ inferInstanceAs (IsIso (((QcohDerived B S hS W).ι ⋙
    (AlgebraicSpace.sheafHom W).obj (op ((pull u).obj C.obj)) ⋙ push f).map φ)),
    isIso_of_isIso_push_sheafHom_pull_map hZ sq hg hYqc hYqs P hP hPc φ⟩

end FourierMukai.Duality
