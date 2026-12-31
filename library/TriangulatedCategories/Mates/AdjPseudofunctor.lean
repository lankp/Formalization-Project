/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Bicategory.Adjunction.Cat
public import Preliminaries.Categories.Bicategory.AdjunctionAdj
public import Preliminaries.Categories.Bicategory.LocallyDiscrete
public import TriangulatedCategories.Mates.AdjointTriple

/-!
# Adjoint pairs of pseudofunctors as pseudofunctors into the bicategory of adjunctions

An adjoint pair of pseudofunctors `(^*, _*)` on a category `S` is the structure
`DCAG.CategoricalPreliminaries.PullPushData S` ([GL26, Remark 7.23 (1)], [Lipman, (3.6.7) (d)]): a
category for every object of `S`, for every morphism `f` an adjunction `f^* ⊣ f_*`, and conjugate
isomorphisms that make `^*` a contravariant and `_*` a covariant pseudofunctor.  It is the same
thing as a pseudofunctor from
the locally discrete bicategory of `Sᵒᵖ` to Mathlib's bicategory `Adj Cat` of categories and
adjunctions: the pseudofunctor sends a morphism `f` to the adjunction `f^* ⊣ f_*`, and its
structure 2-isomorphisms are the pairs of conjugate isomorphisms `(f ≫ g)^* ≅ f^* g^*` and
`g_* f_* ≅ (f ≫ g)_*`, respectively `id^* ≅ id` and `id ≅ id_*`.  Mathlib's
`AlgebraicGeometry.Scheme.Modules.pseudofunctor` has this form.

An adjoint triple `(^*, _*, ^×)` (`DCAG.CategoricalPreliminaries.AdjointTriple`,
[GL26, Remark 7.23 (2)]) has a right adjoint `f^×` of every `f_*` besides; its adjoint pair
`(_*, ^×)` is a pseudofunctor from the locally discrete bicategory of `S` to `Adj Cat`.

## Main definitions

* `PullPushData.toPseudofunctor`: the pseudofunctor `LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat` of an
  adjoint pair `(^*, _*)`.
* `PullPushData.ofPseudofunctor`: the adjoint pair `(^*, _*)` of a pseudofunctor
  `LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat`.
* `PullPushData.equivPseudofunctor`: the two constructions are inverse bijections.
* `AdjointTriple.pushCrossPseudofunctor`: the pseudofunctor `LocallyDiscrete S ⥤ᵖ Adj Cat` of
  the adjoint pair `(_*, ^×)` of an adjoint triple.

## Main results

* `PullPushData.ofPseudofunctor_toPseudofunctor`, `PullPushData.toPseudofunctor_ofPseudofunctor`:
  the two round trips are identities.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* J. Lipman, *Notes on derived functors and Grothendieck duality*, 2009, §3.6.
-/

@[expose] public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor Bicategory Opposite

universe v u v₁ u₁

variable {S : Type u} [Category.{v} S]

namespace PullPushData

/-- The pseudofunctor `LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat` of an adjoint pair of pseudofunctors
`(^*, _*)` on `S`: an object `X` goes to the category `obj X`, a morphism `f` to the adjunction
`f^* ⊣ f_*`, and the structure 2-isomorphisms are the conjugate pairs
`(pullId, pushId⁻¹)` and `(pullComp, pushComp⁻¹)`. -/
@[simps! obj_obj map_l map_r map_adj mapId_hom_τl mapId_hom_τr mapId_inv_τl mapId_inv_τr
  mapComp_hom_τl mapComp_hom_τr mapComp_inv_τl mapComp_inv_τr]
def toPseudofunctor (P : PullPushData.{v, u, v₁, u₁} S) :
    LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat.{v₁, u₁} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X ↦ Adj.mk (Cat.of (P.obj X.unop)))
    (fun f ↦ .mk (P.adj f.unop).toCat)
    (fun X ↦ Adj.iso₂Mk (Cat.Hom.isoMk (P.pullId X.unop)) (Cat.Hom.isoMk (P.pushId X.unop).symm)
      (by
        ext : 1
        simp [Bicategory.toNatTrans_conjugateEquiv, P.conj_id]))
    (fun f g ↦ Adj.iso₂Mk (Cat.Hom.isoMk (P.pullComp g.unop f.unop))
      (Cat.Hom.isoMk (P.pushComp g.unop f.unop).symm)
      (by
        ext : 1
        simp [Bicategory.toNatTrans_conjugateEquiv, Adjunction.ofCat_comp, P.conj_comp]))
    (fun f g h ↦ by
      ext : 2
      have key : (P.pullComp h.unop (g.unop ≫ f.unop)).hom ≫
          Functor.whiskerRight (P.pullComp g.unop f.unop).hom (P.pull h.unop) ≫
            ((P.pull f.unop).associator (P.pull g.unop) (P.pull h.unop)).hom =
          eqToHom (by rw [Category.assoc]) ≫ (P.pullComp (h.unop ≫ g.unop) f.unop).hom ≫
            (P.pull f.unop).whiskerLeft (P.pullComp h.unop g.unop).hom := by
        rw [P.pull_assoc h.unop g.unop f.unop]
        simp
      simp [Cat.Hom₂.eqToHom_toNatTrans, reassoc_of% key, ← Functor.whiskerLeft_comp_assoc])
    (fun f ↦ by
      ext : 2
      simp [Cat.Hom₂.eqToHom_toNatTrans, reassoc_of% P.pull_comp_id f.unop])
    (fun f ↦ by
      ext : 2
      simp [Cat.Hom₂.eqToHom_toNatTrans, reassoc_of% P.pull_id_comp f.unop])

/-- The associativity of a pseudofunctor to `Adj Cat`, on the right adjoints. -/
private lemma mapComp_assoc_inv_τr (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat.{v₁, u₁}) {W X Y Z : S}
    (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (Cat.Hom.toNatIso (Adj.rIso (F.mapComp c.op.toLoc (a ≫ b).op.toLoc))).hom ≫
        Functor.whiskerRight (Cat.Hom.toNatIso (Adj.rIso (F.mapComp b.op.toLoc a.op.toLoc))).hom
          (F.map c.op.toLoc).r.toFunctor ≫
        ((F.map a.op.toLoc).r.toFunctor.associator (F.map b.op.toLoc).r.toFunctor
          (F.map c.op.toLoc).r.toFunctor).hom =
      eqToHom (congrArg (fun h ↦ (F.map (Quiver.Hom.op h).toLoc).r.toFunctor)
        (Category.assoc a b c)) ≫
        (Cat.Hom.toNatIso (Adj.rIso (F.mapComp (b ≫ c).op.toLoc a.op.toLoc))).hom ≫
        Functor.whiskerLeft (F.map a.op.toLoc).r.toFunctor
          (Cat.Hom.toNatIso (Adj.rIso (F.mapComp c.op.toLoc b.op.toLoc))).hom := by
  have h := F.mapComp_assoc_right_inv c.op.toLoc b.op.toLoc a.op.toLoc
  rw [F.toPrelaxFunctor.map₂_associator_hom_eq_eqToHom] at h
  simpa [Cat.Hom₂.eqToHom_toNatTrans] using congr(($h).τr.toNatTrans ≫
    ((F.map a.op.toLoc).r.toFunctor.associator (F.map b.op.toLoc).r.toFunctor
      (F.map c.op.toLoc).r.toFunctor).hom)

/-- The left unit law of a pseudofunctor to `Adj Cat`, on the right adjoints. -/
private lemma mapComp_id_inv_τr (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat.{v₁, u₁}) {X Y : S}
    (f : X ⟶ Y) :
    (Cat.Hom.toNatIso (Adj.rIso (F.mapComp f.op.toLoc (𝟙 X).op.toLoc))).hom ≫
        Functor.whiskerRight (Cat.Hom.toNatIso (Adj.rIso (F.mapId ⟨op X⟩))).hom
          (F.map f.op.toLoc).r.toFunctor =
      eqToHom (congrArg (fun h ↦ (F.map (Quiver.Hom.op h).toLoc).r.toFunctor)
        (Category.id_comp f)) ≫
        (Functor.leftUnitor (F.map f.op.toLoc).r.toFunctor).inv := by
  have h : F.map f.op.toLoc ◁ (F.mapId _).inv ≫ (F.mapComp f.op.toLoc (𝟙 _)).inv =
      (ρ_ (F.map f.op.toLoc)).hom ≫ F.map₂ (ρ_ f.op.toLoc).inv := by
    simp [F.mapComp_id_right_inv]
  rw [F.toPrelaxFunctor.map₂_rightUnitor_inv_eq_eqToHom] at h
  simpa [Cat.Hom₂.eqToHom_toNatTrans] using congr(($h).τr.toNatTrans)

/-- The right unit law of a pseudofunctor to `Adj Cat`, on the right adjoints. -/
private lemma mapId_comp_inv_τr (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat.{v₁, u₁}) {X Y : S}
    (f : X ⟶ Y) :
    (Cat.Hom.toNatIso (Adj.rIso (F.mapComp (𝟙 Y).op.toLoc f.op.toLoc))).hom ≫
        Functor.whiskerLeft (F.map f.op.toLoc).r.toFunctor
          (Cat.Hom.toNatIso (Adj.rIso (F.mapId ⟨op Y⟩))).hom =
      eqToHom (congrArg (fun h ↦ (F.map (Quiver.Hom.op h).toLoc).r.toFunctor)
        (Category.comp_id f)) ≫
        (Functor.rightUnitor (F.map f.op.toLoc).r.toFunctor).inv := by
  have h : (F.mapId _).inv ▷ F.map f.op.toLoc ≫ (F.mapComp (𝟙 _) f.op.toLoc).inv =
      (λ_ (F.map f.op.toLoc)).hom ≫ F.map₂ (λ_ f.op.toLoc).inv := by
    simp [F.mapComp_id_left_inv]
  rw [F.toPrelaxFunctor.map₂_leftUnitor_inv_eq_eqToHom] at h
  simpa [Cat.Hom₂.eqToHom_toNatTrans] using congr(($h).τr.toNatTrans)

/-- The adjoint pair of pseudofunctors `(^*, _*)` on `S` of a pseudofunctor
`F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat`: the category of an object `X` is the category underlying
`F.obj X`, the functors `f^*` and `f_*` are the left and the right adjoint of `F.map f`, the
structure isomorphisms of `^*` are the components on the left adjoints of `F.mapId` and
`F.mapComp`, and those of `_*` are the components on the right adjoints of their inverses. -/
@[simps obj pull push adj pullId pullComp pushId pushComp]
def ofPseudofunctor (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat.{v₁, u₁}) :
    PullPushData.{v, u, v₁, u₁} S where
  obj X := (F.obj ⟨op X⟩).obj
  pull f := (F.map f.op.toLoc).l.toFunctor
  push f := (F.map f.op.toLoc).r.toFunctor
  adj f := Adjunction.ofCat (F.map f.op.toLoc).adj
  pullId X := Cat.Hom.toNatIso (Adj.lIso (F.mapId ⟨op X⟩))
  pushId X := Cat.Hom.toNatIso (Adj.rIso (F.mapId ⟨op X⟩))
  pullComp f g := Cat.Hom.toNatIso (Adj.lIso (F.mapComp g.op.toLoc f.op.toLoc))
  pushComp f g := Cat.Hom.toNatIso (Adj.rIso (F.mapComp g.op.toLoc f.op.toLoc))
  pull_assoc a b c := by
    have h := F.mapComp_assoc_right_hom c.op.toLoc b.op.toLoc a.op.toLoc
    rw [F.toPrelaxFunctor.map₂_associator_inv_eq_eqToHom] at h
    simpa [Cat.Hom₂.eqToHom_toNatTrans] using congr(($h).τl.toNatTrans)
  pull_id_comp f := by
    have h := F.mapComp_id_right_eq_eqToHom f.op.toLoc
    rw [← Category.assoc, ← Iso.eq_comp_inv] at h
    simpa [Cat.Hom₂.eqToHom_toNatTrans] using congr(($h).τl.toNatTrans)
  pull_comp_id f := by
    have h := F.mapComp_id_left_eq_eqToHom f.op.toLoc
    rw [← Category.assoc, ← Iso.eq_comp_inv] at h
    simpa [Cat.Hom₂.eqToHom_toNatTrans] using congr(($h).τl.toNatTrans)
  push_assoc a b c := by exact mapComp_assoc_inv_τr F a b c
  push_id_comp f := by exact mapComp_id_inv_τr F f
  push_comp_id f := by exact mapId_comp_inv_τr F f
  conj_comp f g := by
    rw [← Adjunction.ofCat_comp]
    exact (Bicategory.toNatTrans_conjugateEquiv ..).symm.trans
      congr(($((F.mapComp g.op.toLoc f.op.toLoc).hom.conjugateEquiv_τl)).toNatTrans)
  conj_id X := by
    have h := congr(($((F.mapId ⟨op X⟩).hom.conjugateEquiv_τl)).toNatTrans)
    rwa [Bicategory.toNatTrans_conjugateEquiv] at h

/-- The adjoint pair of pseudofunctors of the pseudofunctor into `Adj Cat` of an adjoint pair
`P` is `P`. -/
@[simp]
theorem ofPseudofunctor_toPseudofunctor (P : PullPushData.{v, u, v₁, u₁} S) :
    ofPseudofunctor P.toPseudofunctor = P :=
  rfl

/-- The pseudofunctor into `Adj Cat` of the adjoint pair of pseudofunctors of a pseudofunctor
`F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat` is `F`. -/
@[simp]
theorem toPseudofunctor_ofPseudofunctor (F : LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat.{v₁, u₁}) :
    (ofPseudofunctor F).toPseudofunctor = F :=
  F.mkPseudofunctor_eq

variable (S) in
/-- **Remark 7.23 (1)** (`rem:abstract_nonsense_for_base_change1`), in Mathlib's form: the
adjoint pairs of pseudofunctors `(^*, _*)` on a category `S` are the pseudofunctors from the
locally discrete bicategory of `Sᵒᵖ` to the bicategory `Adj Cat` of categories and adjunctions.
The bijection sends `(^*, _*)` to the pseudofunctor `f ↦ (f^* ⊣ f_*)`; the conjugacy of the
structure isomorphisms of `^*` and `_*` (`PullPushData.tfae_conj`, [Lipman, (3.6.7) (d) (iii)]) is
the condition that these form 2-morphisms of `Adj Cat`.

Source statement: "A pair $(^{\ast},\, _{\ast})$ with $^{\ast}$ and $_{\ast}$ respectively a
contravariant and covariant pseudofunctor on $\mathbf{S}$ is said to be adjoint if
[Lipman, (3.6.7) (d)] holds.  Note that [Lipman, (3.6.7) (d) (iii)] just means that the
isomorphisms $f^\ast g^\ast \to (gf)^\ast$ and $(gf)_\ast\to g_\ast f_\ast$ are conjugate to each
other, for [Lipman, (3.6.2) and (3.6.2)^op] corresponds to Lemma 7.4 (3) and Lemma 7.4 (2),
respectively."  The remark defines the notion, which is the structure `PullPushData`; this
declaration identifies it with the notion of Mathlib. -/
@[paper GL26 "rem:abstract_nonsense_for_base_change1" "pseudofunctor into Adj Cat", simps]
def equivPseudofunctor :
    PullPushData.{v, u, v₁, u₁} S ≃ (LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj Cat.{v₁, u₁}) where
  toFun := toPseudofunctor
  invFun := ofPseudofunctor
  left_inv := ofPseudofunctor_toPseudofunctor
  right_inv := toPseudofunctor_ofPseudofunctor

end PullPushData

namespace AdjointTriple

/-- The pseudofunctor `LocallyDiscrete S ⥤ᵖ Adj Cat` of the adjoint pair `(_*, ^×)` of an
adjoint triple of pseudofunctors ([GL26, Remark 7.23 (2)]): a morphism `f` goes to the adjunction
`f_* ⊣ f^×`, and the structure 2-isomorphisms are the conjugate pairs `(pushId, crossId⁻¹)` and
`(pushComp, crossComp⁻¹)`.  Its left adjoints are the functors `f_*`, the right adjoints of
`T.toPullPushData.toPseudofunctor`, and its structure isomorphisms on them are the inverses
of the ones there; an adjoint triple is thus a pair of pseudofunctors into `Adj Cat`, one on
`Sᵒᵖ` and one on `S`, that share the pseudofunctor `_*` in this sense. -/
@[simps! obj_obj map_l map_r map_adj mapId_hom_τl mapId_hom_τr mapId_inv_τl mapId_inv_τr
  mapComp_hom_τl mapComp_hom_τr mapComp_inv_τl mapComp_inv_τr]
def pushCrossPseudofunctor (T : AdjointTriple.{v, u, v₁, u₁} S) :
    LocallyDiscrete S ⥤ᵖ Adj Cat.{v₁, u₁} :=
  LocallyDiscrete.mkPseudofunctor
    (fun X ↦ Adj.mk (Cat.of (T.obj X)))
    (fun f ↦ .mk (T.adjCross f).toCat)
    (fun X ↦ Adj.iso₂Mk (Cat.Hom.isoMk (T.pushId X)) (Cat.Hom.isoMk (T.crossId X).symm)
      (by
        ext : 1
        simp [Bicategory.toNatTrans_conjugateEquiv, T.conjCross_id]))
    (fun f g ↦ Adj.iso₂Mk (Cat.Hom.isoMk (T.pushComp f g)) (Cat.Hom.isoMk (T.crossComp f g).symm)
      (by
        ext : 1
        simp [Bicategory.toNatTrans_conjugateEquiv, Adjunction.ofCat_comp, T.conjCross_comp]))
    (fun f g h ↦ by
      ext : 2
      simp [Cat.Hom₂.eqToHom_toNatTrans, reassoc_of% T.push_assoc f g h,
        ← Functor.whiskerLeft_comp_assoc])
    (fun f ↦ by
      ext : 2
      simp [Cat.Hom₂.eqToHom_toNatTrans, reassoc_of% T.push_id_comp f])
    (fun f ↦ by
      ext : 2
      simp [Cat.Hom₂.eqToHom_toNatTrans, reassoc_of% T.push_comp_id f])

end AdjointTriple

end DCAG.CategoricalPreliminaries
