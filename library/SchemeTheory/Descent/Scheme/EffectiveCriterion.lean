/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/Scheme/EffectiveCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.ConstructionsOfSchemes.BoundedFibreDescent.GluingPoints
public import SchemeTheory.Descent.Germs.EffectiveDescentData

/-!
# A criterion for effective descent data

Let `a : X ⟶ S` be a morphism of schemes.

## Main definitions

* `AlgebraicGeometry.DescentData.homOfGluingPullback`,
  `AlgebraicGeometry.DescentData.isoOfGluingPullback`: morphisms and isomorphisms of descent data
  from morphisms compatible with the gluing isomorphisms on fibre products.
* `AlgebraicGeometry.DescentData.canonicalProjection`: the projection of the canonical descent datum
  of `U` to `U`.

## Main results

* `AlgebraicGeometry.DescentData.isEffective_of_isPullback`: a descent datum with scheme `V` is
  effective if there is an invariant morphism from `V` to a scheme `U` over `S` with `V = U ×[S] X`.

## References

* [Stacks Project, Tag 023Z](https://stacks.math.columbia.edu/tag/023Z)
-/

@[expose] public section

noncomputable section

universe u v

namespace AlgebraicGeometry.DescentData

open CategoryTheory Limits

/-! ### Morphisms of descent data for a single morphism -/

section Single

variable {S X : Scheme.{u}} {a : X ⟶ S}
  {D E : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)}

/-- The morphism from the source of the gluing isomorphism of `D` to that of `E` given by a morphism
`u` of the schemes. -/
def srcPullbackMap (u : D.obj () ⟶ E.obj ()) :
    pullback ((D.obj ()).hom ≫ a) a ⟶ pullback ((E.obj ()).hom ≫ a) a :=
  pullback.map _ _ _ _ u.left (𝟙 X) (𝟙 S) (by simp) (by simp)

/-- The morphism from the target of the gluing isomorphism of `D` to that of `E` given by a morphism
`u` of the schemes. -/
def tgtPullbackMap (u : D.obj () ⟶ E.obj ()) :
    pullback a ((D.obj ()).hom ≫ a) ⟶ pullback a ((E.obj ()).hom ≫ a) :=
  pullback.map _ _ _ _ (𝟙 X) u.left (𝟙 S) (by simp) (by simp)

/-- The first component of `srcPullbackMap u` is `u`. -/
@[reassoc (attr := simp)]
lemma srcPullbackMap_fst (u : D.obj () ⟶ E.obj ()) :
    srcPullbackMap u ≫ pullback.fst _ _ = pullback.fst _ _ ≫ u.left :=
  pullback.lift_fst _ _ _

/-- The second component of `srcPullbackMap u` is the identity. -/
@[reassoc (attr := simp)]
lemma srcPullbackMap_snd (u : D.obj () ⟶ E.obj ()) :
    srcPullbackMap u ≫ pullback.snd _ _ = pullback.snd _ _ :=
  (pullback.lift_snd _ _ _).trans (Category.comp_id _)

/-- The first component of `tgtPullbackMap u` is the identity. -/
@[reassoc (attr := simp)]
lemma tgtPullbackMap_fst (u : D.obj () ⟶ E.obj ()) :
    tgtPullbackMap u ≫ pullback.fst _ _ = pullback.fst _ _ :=
  (pullback.lift_fst _ _ _).trans (Category.comp_id _)

/-- The second component of `tgtPullbackMap u` is `u`. -/
@[reassoc (attr := simp)]
lemma tgtPullbackMap_snd (u : D.obj () ⟶ E.obj ()) :
    tgtPullbackMap u ≫ pullback.snd _ _ = pullback.snd _ _ ≫ u.left :=
  pullback.lift_snd _ _ _

/-- The gluing isomorphism on the fibre products in terms of that on the products over `S`. -/
private lemma gluingPullbackIso_hom_eq (D : DescentData (S := S) (X := fun _ : Unit ↦ X)
    (fun _ ↦ a)) :
    (D.gluingPullbackIso () ()).hom =
      (Over.prodLeftIsoPullback ((Over.map a).obj (D.obj ())) (Over.mk a)).inv ≫
        (D.gluing () ()).hom.left.left ≫
          (Over.prodLeftIsoPullback (Over.mk a) ((Over.map a).obj (D.obj ()))).hom := by
  simp only [DescentData.gluingPullbackIso, DescentData.gluingIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Over.forget_map]

/-- A morphism of the schemes of two descent data is compatible with the gluing isomorphisms on the
fibre products if and only if it is with those on the products over `S`. -/
lemma hom_comm_iff_gluingPullback (u : D.obj () ⟶ E.obj ()) :
    (srcPullbackMap u ≫ (E.gluingPullbackIso () ()).hom =
        (D.gluingPullbackIso () ()).hom ≫ tgtPullbackMap u) ↔
      prod.map ((Over.map a).map u) (𝟙 (Over.mk a)) ≫ (E.gluing () ()).hom.left =
        (D.gluing () ()).hom.left ≫ prod.map (𝟙 (Over.mk a)) ((Over.map a).map u) := by
  set sD := Over.prodLeftIsoPullback ((Over.map a).obj (D.obj ())) (Over.mk a) with hsD
  set sE := Over.prodLeftIsoPullback ((Over.map a).obj (E.obj ())) (Over.mk a) with hsE
  set tD := Over.prodLeftIsoPullback (Over.mk a) ((Over.map a).obj (D.obj ())) with htD
  set tE := Over.prodLeftIsoPullback (Over.mk a) ((Over.map a).obj (E.obj ())) with htE
  have hs : srcPullbackMap u =
      sD.inv ≫ (prod.map ((Over.map a).map u) (𝟙 (Over.mk a))).left ≫ sE.hom := by
    simpa [hsD, hsE, srcPullbackMap] using
      (prodMap_left ((Over.map a).map u) (𝟙 (Over.mk a))).symm
  have ht : tgtPullbackMap u =
      tD.inv ≫ (prod.map (𝟙 (Over.mk a)) ((Over.map a).map u)).left ≫ tE.hom := by
    simpa [htD, htE, tgtPullbackMap] using
      (prodMap_left (𝟙 (Over.mk a)) ((Over.map a).map u)).symm
  have hD : (D.gluingPullbackIso () ()).hom =
      sD.inv ≫ (D.gluing () ()).hom.left.left ≫ tD.hom := gluingPullbackIso_hom_eq D
  have hE : (E.gluingPullbackIso () ()).hom =
      sE.inv ≫ (E.gluing () ()).hom.left.left ≫ tE.hom := gluingPullbackIso_hom_eq E
  rw [hs, ht, hD, hE]
  constructor
  · intro h
    apply Over.OverMorphism.ext
    have h' := congrArg (fun k ↦ sD.hom ≫ k ≫ tE.inv) h
    simp only [Category.assoc, Iso.hom_inv_id_assoc,
      Iso.hom_inv_id, Category.comp_id] at h'
    simpa only [Over.comp_left] using h'
  · intro h
    have h' := congrArg (fun k ↦ sD.inv ≫ (Over.Hom.left k) ≫ tE.hom) h
    simp only [Over.comp_left, Category.assoc] at h'
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h'

/-- The morphism of descent data given by a morphism of the schemes that is compatible with the
gluing isomorphisms on the fibre products. -/
def homOfGluingPullback (u : D.obj () ⟶ E.obj ())
    (h : srcPullbackMap u ≫ (E.gluingPullbackIso () ()).hom =
      (D.gluingPullbackIso () ()).hom ≫ tgtPullbackMap u) :
    D ⟶ E where
  hom _ := u
  comm _ _ := (hom_comm_iff_gluingPullback u).mp h

/-- The component of `homOfGluingPullback u h` is `u`. -/
@[simp]
lemma homOfGluingPullback_hom (u : D.obj () ⟶ E.obj ())
    (h : srcPullbackMap u ≫ (E.gluingPullbackIso () ()).hom =
      (D.gluingPullbackIso () ()).hom ≫ tgtPullbackMap u) (i : Unit) :
    (homOfGluingPullback u h).hom i = u := rfl

/-- The isomorphism of descent data given by an isomorphism of the schemes that is compatible with
the gluing isomorphisms on the fibre products. -/
def isoOfGluingPullback (u : D.obj () ≅ E.obj ())
    (h : srcPullbackMap u.hom ≫ (E.gluingPullbackIso () ()).hom =
      (D.gluingPullbackIso () ()).hom ≫ tgtPullbackMap u.hom) :
    D ≅ E where
  hom := homOfGluingPullback u.hom h
  inv := homOfGluingPullback u.inv (by
    have hsrc : srcPullbackMap u.inv ≫ srcPullbackMap u.hom =
        𝟙 (pullback ((E.obj ()).hom ≫ a) a) := by
      apply pullback.hom_ext
      · rw [Category.assoc, srcPullbackMap_fst, srcPullbackMap_fst_assoc, Category.id_comp,
          ← Over.comp_left, u.inv_hom_id, Over.id_left, Category.comp_id]
      · rw [Category.assoc, srcPullbackMap_snd, srcPullbackMap_snd, Category.id_comp]
    have htgt : tgtPullbackMap u.hom ≫ tgtPullbackMap u.inv =
        𝟙 (pullback a ((D.obj ()).hom ≫ a)) := by
      apply pullback.hom_ext
      · rw [Category.assoc, tgtPullbackMap_fst, tgtPullbackMap_fst, Category.id_comp]
      · rw [Category.assoc, tgtPullbackMap_snd, tgtPullbackMap_snd_assoc, Category.id_comp,
          ← Over.comp_left, u.hom_inv_id, Over.id_left, Category.comp_id]
    calc srcPullbackMap u.inv ≫ (D.gluingPullbackIso () ()).hom
        = srcPullbackMap u.inv ≫ ((D.gluingPullbackIso () ()).hom ≫ tgtPullbackMap u.hom) ≫
            tgtPullbackMap u.inv := by
          rw [Category.assoc, htgt, Category.comp_id]
      _ = (srcPullbackMap u.inv ≫ srcPullbackMap u.hom) ≫ (E.gluingPullbackIso () ()).hom ≫
            tgtPullbackMap u.inv := by
          rw [← h]; simp only [Category.assoc]
      _ = (E.gluingPullbackIso () ()).hom ≫ tgtPullbackMap u.inv := by
          rw [hsrc, Category.id_comp])
  hom_inv_id := DescentData.hom_ext fun _ ↦ u.hom_inv_id
  inv_hom_id := DescentData.hom_ext fun _ ↦ u.inv_hom_id

end Single

/-! ### The canonical descent datum -/

section Canonical

variable {S X : Scheme.{u}} (f : X ⟶ S) (U : Over S)

/-- The pullback functor in the definition of the canonical descent datum. -/
abbrev canonicalPullbackFunctor :
    PullbackFunctor (𝟙 S) f (𝟙 S) f (by simp) :=
  pullbackFunctor (𝟙 S) f (𝟙 S) f (by simp)

/-- The scheme of the canonical descent datum of `U` is `U ×[S] X`. -/
def canonicalObjIso :
    (((canonicalFunctor f).obj U).obj ()) ≅ (Over.pullback f).obj U :=
  (canonicalPullbackFunctor f).objIso ((trivialFunctor S).obj U)

/-- The projection of the scheme of the canonical descent datum of `U` to `U`. -/
def canonicalProjection : (((canonicalFunctor f).obj U).obj ()).left ⟶ U.left :=
  (canonicalObjIso f U).hom.left ≫ pullback.fst U.hom f

/-- A morphism to the scheme of the canonical descent datum of `U` is determined by its composites
with the morphisms to `U` and `X`. -/
lemma canonical_hom_ext {W : Scheme.{u}}
    {p q : W ⟶ (((canonicalFunctor f).obj U).obj ()).left}
    (h₁ : p ≫ canonicalProjection f U = q ≫ canonicalProjection f U)
    (h₂ : p ≫ (((canonicalFunctor f).obj U).obj ()).hom =
      q ≫ (((canonicalFunctor f).obj U).obj ()).hom) : p = q := by
  have hiso : IsIso (canonicalObjIso f U).hom.left :=
    ((Over.forget X).mapIso (canonicalObjIso f U)).isIso_hom
  rw [← cancel_mono (canonicalObjIso f U).hom.left]
  apply pullback.hom_ext
  · simpa only [canonicalProjection, Category.assoc] using h₁
  · have hw := Over.w (canonicalObjIso f U).hom
    have h₂' := h₂
    rw [show (((canonicalFunctor f).obj U).obj ()).hom =
        (canonicalObjIso f U).hom.left ≫ ((Over.pullback f).obj U).hom from hw.symm] at h₂'
    simpa only [Category.assoc, Over.pullback_obj_hom] using h₂'

/-- The gluing isomorphism of the trivial descent datum of `U` is compatible with the projections to
`U`. -/
private lemma trivialFunctor_gluingPullbackIso_hom_snd :
    (((trivialFunctor S).obj U).gluingPullbackIso () ()).hom ≫
        pullback.snd (𝟙 S) ((((trivialFunctor S).obj U).obj ()).hom ≫ 𝟙 S) =
      pullback.fst ((((trivialFunctor S).obj U).obj ()).hom ≫ 𝟙 S) (𝟙 S) := by
  have h1 : (Over.prodLeftIsoPullback (Over.mk (𝟙 S))
        ((Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ()))).hom ≫
        pullback.snd (𝟙 S) ((((trivialFunctor S).obj U).obj ()).hom ≫ 𝟙 S) =
      (prod.snd : Over.mk (𝟙 S) ⨯ (Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ()) ⟶
        (Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ())).left :=
    Over.prodLeftIsoPullback_hom_snd ..
  have h2 : Over.Hom.left (Over.Hom.left (((trivialFunctor S).obj U).gluing () ()).hom) ≫
      (prod.snd : Over.mk (𝟙 S) ⨯ (Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ()) ⟶
        (Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ())).left =
      (prod.fst : (Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ()) ⨯ Over.mk (𝟙 S) ⟶
        (Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ())).left := by
    rw [← Over.comp_left]
    refine congrArg Over.Hom.left ?_
    change (prod.braiding ((Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ()))
        (Over.mk (𝟙 S))).hom ≫ prod.snd = prod.fst
    simp
  have h3 : (Over.prodLeftIsoPullback
        ((Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ())) (Over.mk (𝟙 S))).inv ≫
      (prod.fst : (Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ()) ⨯ Over.mk (𝟙 S) ⟶
        (Over.map (𝟙 S)).obj (((trivialFunctor S).obj U).obj ())).left =
      pullback.fst ((((trivialFunctor S).obj U).obj ()).hom ≫ 𝟙 S) (𝟙 S) :=
    Over.prodLeftIsoPullback_inv_fst ..
  simp only [DescentData.gluingPullbackIso, DescentData.gluingIso, Iso.trans_hom, Iso.symm_hom,
    Functor.mapIso_hom, Over.forget_map, Category.assoc]
  rw [h1, h2, h3]

/-- The projection of the canonical descent datum of `U` to `U` is invariant under the gluing
isomorphism. -/
lemma canonicalFunctor_gluingPullbackIso_hom_snd_projection :
    (((canonicalFunctor f).obj U).gluingPullbackIso () ()).hom ≫ pullback.snd _ _ ≫
        canonicalProjection f U =
      pullback.fst _ _ ≫ canonicalProjection f U := by
  have hglue := (canonicalPullbackFunctor f).gluing ((trivialFunctor S).obj U)
  have hcomp := congrArg
    (fun k ↦ k ≫ pullback.snd (𝟙 S) ((((trivialFunctor S).obj U).obj ()).hom ≫ 𝟙 S)) hglue
  simp only [Category.assoc] at hcomp
  rw [(canonicalPullbackFunctor f).targetMap_snd ((trivialFunctor S).obj U)] at hcomp
  rw [trivialFunctor_gluingPullbackIso_hom_snd,
    (canonicalPullbackFunctor f).sourceMap_fst ((trivialFunctor S).obj U)] at hcomp
  exact hcomp

end Canonical

/-! ### The criterion -/

section Criterion

variable {S X : Scheme.{u}} {a : X ⟶ S}
  {D : DescentData (S := S) (X := fun _ : Unit ↦ X) (fun _ ↦ a)}

/-- Let `D` be a descent datum relative to `a : X ⟶ S` with scheme `V`, and `φ : V ⟶ U` a morphism
to a scheme over `S` with `V = U ×[S] X`. If `φ` is invariant under the gluing isomorphism, then `D`
is effective. -/
theorem isEffective_of_isPullback (U : Over S) (φ : (D.obj ()).left ⟶ U.left)
    (hpb : IsPullback φ (D.obj ()).hom U.hom a)
    (hinv : (D.gluingPullbackIso () ()).hom ≫ pullback.snd _ _ ≫ φ =
      pullback.fst _ _ ≫ φ) :
    D.IsEffective := by
  -- the isomorphism of underlying schemes over `X`
  let e₀ : (D.obj ()).left ≅ pullback U.hom a := hpb.isoPullback
  let e : D.obj () ≅ (Over.pullback a).obj U :=
    Over.isoMk e₀ (by simpa only [Over.pullback_obj_hom] using hpb.isoPullback_hom_snd)
  let u : D.obj () ⟶ ((canonicalFunctor a).obj U).obj () :=
    e.hom ≫ (canonicalObjIso a U).inv
  have hφ : u.left ≫ canonicalProjection a U = φ := by
    simp only [u, canonicalProjection, Over.comp_left, Category.assoc]
    rw [← Category.assoc ((canonicalObjIso a U).inv.left), Over.inv_left_hom_left,
      Category.id_comp]
    simpa only [e, Over.isoMk_hom_left] using hpb.isoPullback_hom_fst
  have hu : IsIso u := by
    have : IsIso (canonicalObjIso a U).inv := Iso.isIso_inv _
    have : IsIso e.hom := Iso.isIso_hom _
    infer_instance
  -- the compatibility square, checked on the three components of the target
  have hcomm : srcPullbackMap u ≫ (((canonicalFunctor a).obj U).gluingPullbackIso () ()).hom =
      (D.gluingPullbackIso () ()).hom ≫ tgtPullbackMap u := by
    apply pullback.hom_ext
    · rw [Category.assoc, gluingPullbackIso_hom_fst', srcPullbackMap_fst_assoc,
        Category.assoc, tgtPullbackMap_fst, gluingPullbackIso_hom_fst', Over.w u]
    · apply canonical_hom_ext a U
      · rw [Category.assoc, Category.assoc,
          canonicalFunctor_gluingPullbackIso_hom_snd_projection,
          srcPullbackMap_fst_assoc, hφ, Category.assoc, Category.assoc,
          tgtPullbackMap_snd_assoc, hφ, hinv]
      · rw [Category.assoc, Category.assoc, gluingPullbackIso_hom_snd, srcPullbackMap_snd,
          Category.assoc, Category.assoc, tgtPullbackMap_snd_assoc, Over.w u,
          gluingPullbackIso_hom_snd]
  exact ⟨U, ⟨(isoOfGluingPullback (asIso u) hcomm).symm⟩⟩

end Criterion

end AlgebraicGeometry.DescentData
