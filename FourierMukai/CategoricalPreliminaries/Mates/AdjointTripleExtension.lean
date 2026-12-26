/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.Mates.PullPseudofunctor
import FourierMukai.CategoricalPreliminaries.Mates.AdjointTriple
import FourierMukai.ForMathlib.CategoryTheory.Adjunction.Mates

/-!
# Existence and uniqueness of adjoint triples of pseudofunctors

[GL26, Remark 7.23 (3)]: given a contravariant pseudofunctor `^*` (or a covariant pseudofunctor
`_*`) on a category `S` and, for every morphism `f`, an adjoint triple `f^* ⊣ f_* ⊣ f^×`, the
data extend uniquely to an adjoint triple of pseudofunctors `(^*, _*, ^×)`
([Lipman, (3.6.8.1)] and its dual).  The structure isomorphisms of the two other pseudofunctors
are the conjugates of the given ones, and their pseudofunctor axioms follow by conjugation.

## Main definitions

* `FourierMukai.CategoricalPreliminaries.PullPushData.ofPush`: the adjoint pair `(^*, _*)` with `^*`
  induced by conjugation from a covariant pseudofunctor `_*`.
* `FourierMukai.CategoricalPreliminaries.AdjointTriple.ofPullPushData`: the adjoint triple with `^×`
  induced by conjugation from an adjoint pair `(^*, _*)`.
* `FourierMukai.CategoricalPreliminaries.AdjointTriple.ofPull`, `AdjointTriple.ofPush`: the adjoint
  triple extending a contravariant pseudofunctor `^*`, resp. a covariant pseudofunctor `_*`, with
  adjoint triples `f^* ⊣ f_* ⊣ f^×`.

## Main results

* `AdjointTriple.existsUnique_isAdjointTriple_of_pull`, `existsUnique_isAdjointTriple_of_push`
  (Remark 7.23 (3)): a pseudofunctor `^*`, resp. `_*`, with adjoint triples `f^* ⊣ f_* ⊣ f^×`
  extends in exactly one way to an adjoint triple of pseudofunctors.
* `PullPushData.pull_assoc_of_push_assoc`, `pull_id_comp_of_push_id_comp`,
  `pull_comp_id_of_push_comp_id`: the pseudofunctor axioms pass from `_*` to a conjugate `^*`.
* `PullPushData.pushComp_eq`, `PullPushData.pullComp_eq`, `AdjointTriple.crossComp_eq` and their
  unit versions: in every adjoint triple, the structure isomorphisms of each pseudofunctor are the
  conjugates of those of its neighbour, so that any one of the three pseudofunctor structures
  determines the other two.

* `AdjointTriple.isAdjointTriple_iff` (Remark 7.23 (2)): the adjoint pair `(_*, ^×)` in terms of
  the bijections on morphisms.
* `IsAdjointTriple.dual` (Remark 7.23 (4)): the dual of an adjoint triple.

## Implementation notes

The predicate `FourierMukai.CategoricalPreliminaries.IsAdjointTriple` (data `(^*, _*, ^×)` with
adjunctions and structure isomorphisms form an adjoint triple of pseudofunctors) is in
`CategoricalPreliminaries/Defs.lean`.  The direction from `^*` to `_*` is
`FourierMukai.CategoricalPreliminaries.PullPseudofunctor.toPullPushData`;
`AdjointTriple.ofPull` starts from it.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* J. Lipman, *Notes on derived functors and Grothendieck duality*, 2009, §3.6.
-/

open CategoryTheory Functor

universe v u v₁ u₁

namespace FourierMukai.CategoricalPreliminaries

variable {S : Type u} [Category.{v} S]

namespace PullPushData

section Transfer

variable {obj : S → Type u₁} [∀ X, Category.{v₁} (obj X)]
  {pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X} {push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y}
  (adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f)

/-- An `eqToHom` between pullbacks along equal morphisms is conjugate to the `eqToHom` between
the pushforwards. -/
lemma conjugateEquiv_eqToHom {X Y : S} {k₁ k₂ : X ⟶ Y} (e : k₁ = k₂) :
    conjugateEquiv (adj k₂) (adj k₁) (eqToHom (by rw [e])) = eqToHom (by rw [e]) := by
  subst e
  simp [conjugateEquiv_id]

variable {pullComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f}
  {pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g}

include adj in
/-- The conjugacy of composition isomorphisms, for the inverse isomorphisms. -/
lemma conjugateEquiv_inv_eq_hom {X Y Z : S} {f : X ⟶ Y} {g : Y ⟶ Z}
    (h : conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (pullComp f g).hom =
      (pushComp f g).inv) :
    conjugateEquiv (adj (f ≫ g)) ((adj g).comp (adj f)) (pullComp f g).inv =
      (pushComp f g).hom := by
  rw [← cancel_epi (pushComp f g).inv, Iso.inv_hom_id, ← h, conjugateEquiv_comp, Iso.inv_hom_id,
    conjugateEquiv_id]

/-- The associativity of a covariant pseudofunctor `_*` passes to the conjugate composition
isomorphisms of the left adjoints `^*`. -/
theorem pull_assoc_of_push_assoc (hconj : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z),
      conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (pullComp f g).hom = (pushComp f g).inv)
    {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z)
    (h : (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
        (Functor.associator (push a) (push b) (push c)).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
        whiskerLeft (push a) (pushComp b c).hom) :
    (pullComp (a ≫ b) c).hom ≫ whiskerLeft (pull c) (pullComp a b).hom =
      eqToHom (by rw [Category.assoc]) ≫ (pullComp a (b ≫ c)).hom ≫
        whiskerRight (pullComp b c).hom (pull a) ≫
          (Functor.associator (pull c) (pull b) (pull a)).hom := by
  rw [← conjugateEquiv_inv_eq_hom adj (hconj (a ≫ b) c),
    ← conjugateEquiv_inv_eq_hom adj (hconj a b), ← conjugateEquiv_inv_eq_hom adj (hconj a (b ≫ c)),
    ← conjugateEquiv_inv_eq_hom adj (hconj b c),
    ← conjugateEquiv_whiskerLeft (adj (a ≫ b)) ((adj b).comp (adj a)) (adj c),
    ← conjugateEquiv_whiskerRight (adj (b ≫ c)) ((adj c).comp (adj b)) (adj a),
    ← conjugateEquiv_associator_hom (adj c) (adj b) (adj a), conjugateEquiv_comp,
    conjugateEquiv_comp, ← conjugateEquiv_eqToHom adj (Category.assoc a b c).symm,
    conjugateEquiv_comp, conjugateEquiv_comp] at h
  have key := (conjugateEquiv _ _).injective h
  rw [← cancel_mono (whiskerLeft (pull c) (pullComp a b).inv ≫ (pullComp (a ≫ b) c).inv)]
  simp only [Category.assoc] at key ⊢
  rw [key]
  simp [← whiskerLeft_comp_assoc, ← whiskerRight_comp_assoc]

variable {pullId : ∀ X : S, pull (𝟙 X) ≅ 𝟭 (obj X)} {pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X)}

include adj in
/-- The conjugacy of unit isomorphisms, for the inverse isomorphisms. -/
lemma conjugateEquiv_inv_eq_hom_id {X : S}
    (h : conjugateEquiv Adjunction.id (adj (𝟙 X)) (pullId X).hom = (pushId X).inv) :
    conjugateEquiv (adj (𝟙 X)) Adjunction.id (pullId X).inv = (pushId X).hom := by
  rw [← cancel_epi (pushId X).inv, Iso.inv_hom_id, ← h, conjugateEquiv_comp, Iso.inv_hom_id,
    conjugateEquiv_id]

/-- The left unitality of a covariant pseudofunctor `_*` passes to the conjugate structure
isomorphisms of the left adjoints `^*`. -/
theorem pull_id_comp_of_push_id_comp (hconj : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z),
      conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (pullComp f g).hom = (pushComp f g).inv)
    (hconjId : ∀ X : S, conjugateEquiv Adjunction.id (adj (𝟙 X)) (pullId X).hom = (pushId X).inv)
    {X Y : S} (f : X ⟶ Y)
    (h : (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv) :
    (pullComp (𝟙 X) f).hom ≫ whiskerLeft (pull f) (pullId X).hom =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (pull f)).inv := by
  rw [← conjugateEquiv_inv_eq_hom adj (hconj (𝟙 X) f),
    ← conjugateEquiv_inv_eq_hom_id adj (hconjId X),
    ← conjugateEquiv_whiskerLeft (adj (𝟙 X)) Adjunction.id (adj f),
    ← conjugateEquiv_rightUnitor_hom (adj f),
    ← conjugateEquiv_eqToHom adj (Category.id_comp f).symm, conjugateEquiv_comp,
    conjugateEquiv_comp] at h
  have key := (conjugateEquiv _ _).injective h
  rw [← cancel_mono (whiskerLeft (pull f) (pullId X).inv ≫ (pullComp (𝟙 X) f).inv)]
  simp only [Category.assoc] at key ⊢
  conv_rhs => rw [key]
  simp [← whiskerLeft_comp_assoc]

/-- The right unitality of a covariant pseudofunctor `_*` passes to the conjugate structure
isomorphisms of the left adjoints `^*`. -/
theorem pull_comp_id_of_push_comp_id (hconj : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z),
      conjugateEquiv ((adj g).comp (adj f)) (adj (f ≫ g)) (pullComp f g).hom = (pushComp f g).inv)
    (hconjId : ∀ X : S, conjugateEquiv Adjunction.id (adj (𝟙 X)) (pullId X).hom = (pushId X).inv)
    {X Y : S} (f : X ⟶ Y)
    (h : (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv) :
    (pullComp f (𝟙 Y)).hom ≫ whiskerRight (pullId Y).hom (pull f) =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (pull f)).inv := by
  rw [← conjugateEquiv_inv_eq_hom adj (hconj f (𝟙 Y)),
    ← conjugateEquiv_inv_eq_hom_id adj (hconjId Y),
    ← conjugateEquiv_whiskerRight (adj (𝟙 Y)) Adjunction.id (adj f),
    ← conjugateEquiv_leftUnitor_hom (adj f),
    ← conjugateEquiv_eqToHom adj (Category.comp_id f).symm, conjugateEquiv_comp,
    conjugateEquiv_comp] at h
  have key := (conjugateEquiv _ _).injective h
  rw [← cancel_mono (whiskerRight (pullId Y).inv (pull f) ≫ (pullComp f (𝟙 Y)).inv)]
  simp only [Category.assoc] at key ⊢
  conv_rhs => rw [key]
  simp [← whiskerRight_comp_assoc]

end Transfer

variable (P : PullPushData.{v, u, v₁, u₁} S)

/-- The conjugacy `conj_id` for the inverse isomorphisms. -/
lemma conj_id_inv (X : S) :
    conjugateEquiv (P.adj (𝟙 X)) Adjunction.id (P.pullId X).inv = (P.pushId X).hom :=
  conjugateEquiv_inv_eq_hom_id P.adj (P.conj_id X)

/-- **Uniqueness of `_*` given `^*`**: the composition isomorphisms of `_*` are the conjugates of
those of `^*`. -/
theorem pushComp_eq {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.pushComp f g =
      (conjugateIsoEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g)) (P.pullComp f g)).symm :=
  Iso.ext (P.conj_comp_inv f g).symm

/-- **Uniqueness of `_*` given `^*`**: the unit isomorphisms of `_*` are the conjugates of those
of `^*`. -/
theorem pushId_eq (X : S) :
    P.pushId X = (conjugateIsoEquiv Adjunction.id (P.adj (𝟙 X)) (P.pullId X)).symm :=
  Iso.ext (P.conj_id_inv X).symm

/-- **Uniqueness of `^*` given `_*`**: the composition isomorphisms of `^*` are the conjugates of
those of `_*`. -/
theorem pullComp_eq {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.pullComp f g =
      (conjugateIsoEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))).symm (P.pushComp f g).symm :=
  Iso.ext ((conjugateEquiv _ _).eq_symm_apply.2 (P.conj_comp f g))

/-- **Uniqueness of `^*` given `_*`**: the unit isomorphisms of `^*` are the conjugates of those
of `_*`. -/
theorem pullId_eq (X : S) :
    P.pullId X = (conjugateIsoEquiv Adjunction.id (P.adj (𝟙 X))).symm (P.pushId X).symm :=
  Iso.ext ((conjugateEquiv _ _).eq_symm_apply.2 (P.conj_id X))

set_option linter.checkUnivs false in
/-- **Remark 7.23 (3)**, the adjoint pair from `_*` (the dual of [Lipman, (3.6.8.1)]): from a
covariant pseudofunctor `_*` on `S` (values `push f`, unit and composition isomorphisms and their
three axioms) and adjunctions `f^* ⊣ f_*`, the adjoint pair of pseudofunctors `(^*, _*)` whose
structure isomorphisms of `^*` are the conjugates of those of `_*`; the axioms of `^*` are
`pull_assoc_of_push_assoc`, `pull_id_comp_of_push_id_comp`, `pull_comp_id_of_push_comp_id`. -/
@[simps]
def ofPush (obj : S → Type u₁) [∀ X, Category.{v₁} (obj X)]
    (pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X) (push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y)
    (adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f) (pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X))
    (pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g)
    (push_assoc : ∀ {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
      (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
          (Functor.associator (push a) (push b) (push c)).hom =
        eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
          whiskerLeft (push a) (pushComp b c).hom)
    (push_id_comp : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
        eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv)
    (push_comp_id : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
        eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv) :
    PullPushData.{v, u, v₁, u₁} S where
  obj := obj
  pull := pull
  push := push
  adj := adj
  pullId X := (conjugateIsoEquiv Adjunction.id (adj (𝟙 X))).symm (pushId X).symm
  pullComp f g := (conjugateIsoEquiv ((adj g).comp (adj f)) (adj (f ≫ g))).symm (pushComp f g).symm
  pushId := pushId
  pushComp := pushComp
  pull_assoc a b c := pull_assoc_of_push_assoc adj (pushComp := pushComp)
    (pullComp := fun f g ↦
      (conjugateIsoEquiv ((adj g).comp (adj f)) (adj (f ≫ g))).symm (pushComp f g).symm)
    (fun _ _ ↦ (conjugateEquiv _ _).apply_symm_apply _) a b c (push_assoc a b c)
  pull_id_comp f := pull_id_comp_of_push_id_comp adj (pushComp := pushComp) (pushId := pushId)
    (pullComp := fun f g ↦
      (conjugateIsoEquiv ((adj g).comp (adj f)) (adj (f ≫ g))).symm (pushComp f g).symm)
    (pullId := fun X ↦ (conjugateIsoEquiv Adjunction.id (adj (𝟙 X))).symm (pushId X).symm)
    (fun _ _ ↦ (conjugateEquiv _ _).apply_symm_apply _)
    (fun _ ↦ (conjugateEquiv _ _).apply_symm_apply _) f (push_id_comp f)
  pull_comp_id f := pull_comp_id_of_push_comp_id adj (pushComp := pushComp) (pushId := pushId)
    (pullComp := fun f g ↦
      (conjugateIsoEquiv ((adj g).comp (adj f)) (adj (f ≫ g))).symm (pushComp f g).symm)
    (pullId := fun X ↦ (conjugateIsoEquiv Adjunction.id (adj (𝟙 X))).symm (pushId X).symm)
    (fun _ _ ↦ (conjugateEquiv _ _).apply_symm_apply _)
    (fun _ ↦ (conjugateEquiv _ _).apply_symm_apply _) f (push_comp_id f)
  push_assoc := push_assoc
  push_id_comp := push_id_comp
  push_comp_id := push_comp_id
  conj_comp _ _ := (conjugateEquiv _ _).apply_symm_apply _
  conj_id _ := (conjugateEquiv _ _).apply_symm_apply _

end PullPushData

namespace AdjointTriple

variable (T : AdjointTriple.{v, u, v₁, u₁} S)

/-- **Uniqueness of `^×` given `_*`**: the composition isomorphisms of `^×` are the conjugates of
those of `_*`. -/
theorem crossComp_eq {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    T.crossComp f g = (conjugateIsoEquiv ((T.adjCross f).comp (T.adjCross g)) (T.adjCross (f ≫ g))
      (T.pushComp f g)).symm :=
  Iso.ext (T.conjCross_comp_inv f g).symm

/-- **Uniqueness of `^×` given `_*`**: the unit isomorphisms of `^×` are the conjugates of those
of `_*`. -/
theorem crossId_eq (X : S) :
    T.crossId X = (conjugateIsoEquiv Adjunction.id (T.adjCross (𝟙 X)) (T.pushId X)).symm :=
  Iso.ext (T.conjCross_id_inv X).symm

set_option linter.checkUnivs false in
/-- **Remark 7.23 (3)**, `^×` from `_*` ([Lipman, (3.6.8.1)]): from an adjoint pair of
pseudofunctors `(^*, _*)` and adjunctions `f_* ⊣ f^×`, the adjoint triple whose structure
isomorphisms of `^×` are the conjugates of those of `_*`.  The conjugacy conditions hold by
definition, and the pseudofunctor axioms of `^×` are `cross_assoc`, `cross_id_comp`,
`cross_comp_id`. -/
@[simps toPullPushData cross adjCross]
def ofPullPushData (P : PullPushData.{v, u, v₁, u₁} S)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → P.obj Y ⥤ P.obj X)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), P.push f ⊣ cross f) : AdjointTriple.{v, u, v₁, u₁} S where
  toPullPushData := P
  cross := cross
  adjCross := adjCross
  crossId X := (conjugateIsoEquiv Adjunction.id (adjCross (𝟙 X)) (P.pushId X)).symm
  crossComp f g :=
    (conjugateIsoEquiv ((adjCross f).comp (adjCross g)) (adjCross (f ≫ g)) (P.pushComp f g)).symm
  conjCross_comp _ _ := rfl
  conjCross_id _ := rfl

/-- The composition isomorphisms of `^×` in `ofPullPushData` are the conjugate ones. -/
lemma ofPullPushData_crossComp (P : PullPushData.{v, u, v₁, u₁} S)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → P.obj Y ⥤ P.obj X)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), P.push f ⊣ cross f) {X Y Z : S} (f : X ⟶ Y)
    (g : Y ⟶ Z) :
    (ofPullPushData P cross adjCross).crossComp f g =
      (conjugateIsoEquiv ((adjCross f).comp (adjCross g)) (adjCross (f ≫ g))
        (P.pushComp f g)).symm :=
  rfl

/-- The unit isomorphisms of `^×` in `ofPullPushData` are the conjugate ones. -/
lemma ofPullPushData_crossId (P : PullPushData.{v, u, v₁, u₁} S)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → P.obj Y ⥤ P.obj X)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), P.push f ⊣ cross f) (X : S) :
    (ofPullPushData P cross adjCross).crossId X =
      (conjugateIsoEquiv Adjunction.id (adjCross (𝟙 X)) (P.pushId X)).symm :=
  rfl

set_option linter.checkUnivs false in
/-- **Remark 7.23 (3)**, existence from `^*` ([Lipman, (3.6.8.1)]): a contravariant pseudofunctor
`^*` with adjoint triples `f^* ⊣ f_* ⊣ f^×` extends to an adjoint triple of pseudofunctors, whose
`obj`, `pull`, `push`, `cross`, `adj`, `adjCross`, `pullId`, `pullComp` are the given ones; the
structure isomorphisms of `_*` and `^×` are the conjugates of those of `^*` and `_*`.  It is
reducible so that the lemmas of `ofPullPushData` and `PullPseudofunctor.toPullPushData` apply. -/
abbrev ofPull (P : PullPseudofunctor.{v, u, v₁, u₁} S)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → P.obj Y ⥤ P.obj X)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), P.push f ⊣ cross f) : AdjointTriple.{v, u, v₁, u₁} S :=
  ofPullPushData P.toPullPushData cross adjCross

set_option linter.checkUnivs false in
/-- **Remark 7.23 (3)**, existence from `_*` (the dual of [Lipman, (3.6.8.1)]): a covariant
pseudofunctor `_*` with adjoint triples `f^* ⊣ f_* ⊣ f^×` extends to an adjoint triple of
pseudofunctors, whose `obj`, `pull`, `push`, `cross`, `adj`, `adjCross`, `pushId`, `pushComp` are
the given ones; the structure isomorphisms of `^*` and `^×` are the conjugates of those of `_*`.
It is reducible so that the lemmas of `ofPullPushData` and `PullPushData.ofPush` apply. -/
abbrev ofPush (obj : S → Type u₁) [∀ X, Category.{v₁} (obj X)]
    (pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X) (push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X)
    (adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), push f ⊣ cross f)
    (pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X))
    (pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g)
    (push_assoc : ∀ {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
      (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
          (Functor.associator (push a) (push b) (push c)).hom =
        eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
          whiskerLeft (push a) (pushComp b c).hom)
    (push_id_comp : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
        eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv)
    (push_comp_id : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
        eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv) :
    AdjointTriple.{v, u, v₁, u₁} S :=
  ofPullPushData (PullPushData.ofPush obj pull push adj pushId pushComp push_assoc push_id_comp
    push_comp_id) cross adjCross

/-- The structure isomorphisms of an adjoint triple satisfy `IsAdjointTriple`. -/
theorem isAdjointTriple :
    IsAdjointTriple T.obj T.pull T.push T.cross T.adj T.adjCross T.pullId T.pullComp T.pushId
      T.pushComp T.crossId T.crossComp where
  pull_assoc := T.pull_assoc
  pull_id_comp := T.pull_id_comp
  pull_comp_id := T.pull_comp_id
  push_assoc := T.push_assoc
  push_id_comp := T.push_id_comp
  push_comp_id := T.push_comp_id
  conj_comp := T.conj_comp
  conj_id := T.conj_id
  conjCross_comp := T.conjCross_comp
  conjCross_id := T.conjCross_id

set_option linter.checkUnivs false in
/-- The adjoint triple of data satisfying `IsAdjointTriple`. -/
@[simps toPullPushData_obj toPullPushData_pull toPullPushData_push toPullPushData_adj cross adjCross
  toPullPushData_pullId toPullPushData_pullComp toPullPushData_pushId toPullPushData_pushComp
  crossId crossComp]
def ofIsAdjointTriple {obj : S → Type u₁} [∀ X, Category.{v₁} (obj X)]
    {pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X} {push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y}
    {cross : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X}
    {adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f}
    {adjCross : ∀ {X Y : S} (f : X ⟶ Y), push f ⊣ cross f}
    {pullId : ∀ X : S, pull (𝟙 X) ≅ 𝟭 (obj X)}
    {pullComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f}
    {pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X)}
    {pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g}
    {crossId : ∀ X : S, cross (𝟙 X) ≅ 𝟭 (obj X)}
    {crossComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f}
    (h : IsAdjointTriple obj pull push cross adj adjCross pullId pullComp pushId pushComp crossId
      crossComp) : AdjointTriple.{v, u, v₁, u₁} S where
  obj := obj
  pull := pull
  push := push
  adj := adj
  pullId := pullId
  pullComp := pullComp
  pushId := pushId
  pushComp := pushComp
  pull_assoc := h.pull_assoc
  pull_id_comp := h.pull_id_comp
  pull_comp_id := h.pull_comp_id
  push_assoc := h.push_assoc
  push_id_comp := h.push_id_comp
  push_comp_id := h.push_comp_id
  conj_comp := h.conj_comp
  conj_id := h.conj_id
  cross := cross
  adjCross := adjCross
  crossId := crossId
  crossComp := crossComp
  conjCross_comp := h.conjCross_comp
  conjCross_id := h.conjCross_id

set_option linter.checkUnivs false in
/-- **Remark 7.23 (3)** (`rem:abstract_nonsense_for_base_change3`), existence and uniqueness from
`^*`: a contravariant pseudofunctor `^*` on `S` (`P`, with its axioms) and adjoint triples
`f^* ⊣ f_* ⊣ f^×` extend in exactly one way to an adjoint triple of pseudofunctors: there is
exactly one choice of unit and composition isomorphisms of `_*` and `^×` with which the data form
an adjoint triple (`IsAdjointTriple`).  The extension is `AdjointTriple.ofPull`; the structure
isomorphisms are the conjugates of those of `^*` (`PullPushData.pushComp_eq`, `crossComp_eq`).

Source statement: "Suppose we have a contravariant $^{\ast}$ or a covariant $_{\ast}$ pseudofunctor
on $\mathbf{S}$.  Suppose furthermore that for each morphism $f\colon X\to Y$ on $\mathbf{S}$,
there is an adjoint triple $f^\ast\dashv f_\ast\dashv f^\times$, that we fix for each $f$.  Then
the data of these adjoint triples extend uniquely to an adjoint triple of pseudofunctors
$(^{\ast},\, _{\ast},\, ^{\times})$.  Indeed, this is a straight application of the argument in
[Lipman, (3.6.8.1) and its dual]." -/
@[paper GL26 "rem:abstract_nonsense_for_base_change3" "from ^*"]
theorem existsUnique_isAdjointTriple_of_pull
    (P : PullPseudofunctor.{v, u, v₁, u₁} S)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → P.obj Y ⥤ P.obj X)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), P.push f ⊣ cross f) :
    ∃! d : (∀ X : S, P.push (𝟙 X) ≅ 𝟭 (P.obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P.push (f ≫ g) ≅ P.push f ⋙ P.push g) ×
        (∀ X : S, cross (𝟙 X) ≅ 𝟭 (P.obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f),
      IsAdjointTriple P.obj P.pull P.push cross P.adj adjCross P.pullId P.pullComp d.1 d.2.1
        d.2.2.1 d.2.2.2 := by
  let T := ofPull P cross adjCross
  refine ⟨⟨T.pushId, T.pushComp, T.crossId, T.crossComp⟩, T.isAdjointTriple, ?_⟩
  rintro ⟨pushId, pushComp, crossId, crossComp⟩ h
  let T' := ofIsAdjointTriple h
  have hId (X : S) : pushId X = T.pushId X :=
    (PullPushData.pushId_eq T'.toPullPushData X).trans
      (PullPushData.pushId_eq T.toPullPushData X).symm
  have hComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : pushComp f g = T.pushComp f g :=
    (PullPushData.pushComp_eq T'.toPullPushData f g).trans
      (PullPushData.pushComp_eq T.toPullPushData f g).symm
  refine Prod.ext (funext hId) (Prod.ext ?_ (Prod.ext (funext fun X ↦ ?_) ?_))
  · funext X Y Z f g
    exact hComp f g
  · exact (T'.crossId_eq X).trans ((congrArg (fun i ↦ (conjugateIsoEquiv Adjunction.id
      (adjCross (𝟙 X)) i).symm) (hId X)).trans (T.crossId_eq X).symm)
  · funext X Y Z f g
    exact (T'.crossComp_eq f g).trans ((congrArg (fun i ↦ (conjugateIsoEquiv
      ((adjCross f).comp (adjCross g)) (adjCross (f ≫ g)) i).symm) (hComp f g)).trans
        (T.crossComp_eq f g).symm)

set_option linter.checkUnivs false in
/-- **Remark 7.23 (3)** (`rem:abstract_nonsense_for_base_change3`), existence and uniqueness from
`_*`: a covariant pseudofunctor `_*` on `S` (with its axioms) and adjoint triples
`f^* ⊣ f_* ⊣ f^×` extend in exactly one way to an adjoint triple of pseudofunctors: there is
exactly one choice of unit and composition isomorphisms of `^*` and `^×` with which the data form
an adjoint triple (`IsAdjointTriple`).  The extension is `AdjointTriple.ofPush`; the structure
isomorphisms are the conjugates of those of `_*` (`PullPushData.pullComp_eq`, `crossComp_eq`).

Source statement: "Suppose we have a contravariant $^{\ast}$ or a covariant $_{\ast}$ pseudofunctor
on $\mathbf{S}$.  Suppose furthermore that for each morphism $f\colon X\to Y$ on $\mathbf{S}$,
there is an adjoint triple $f^\ast\dashv f_\ast\dashv f^\times$, that we fix for each $f$.  Then
the data of these adjoint triples extend uniquely to an adjoint triple of pseudofunctors
$(^{\ast},\, _{\ast},\, ^{\times})$.  Indeed, this is a straight application of the argument in
[Lipman, (3.6.8.1) and its dual]." -/
@[paper GL26 "rem:abstract_nonsense_for_base_change3" "from _*"]
theorem existsUnique_isAdjointTriple_of_push (obj : S → Type u₁) [∀ X, Category.{v₁} (obj X)]
    (pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X) (push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X)
    (adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), push f ⊣ cross f)
    (pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X))
    (pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g)
    (push_assoc : ∀ {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
      (pushComp (a ≫ b) c).hom ≫ whiskerRight (pushComp a b).hom (push c) ≫
          (Functor.associator (push a) (push b) (push c)).hom =
        eqToHom (by rw [Category.assoc]) ≫ (pushComp a (b ≫ c)).hom ≫
          whiskerLeft (push a) (pushComp b c).hom)
    (push_id_comp : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp (𝟙 X) f).hom ≫ whiskerRight (pushId X).hom (push f) =
        eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (push f)).inv)
    (push_comp_id : ∀ {X Y : S} (f : X ⟶ Y),
      (pushComp f (𝟙 Y)).hom ≫ whiskerLeft (push f) (pushId Y).hom =
        eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (push f)).inv) :
    ∃! d : (∀ X : S, pull (𝟙 X) ≅ 𝟭 (obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f) ×
        (∀ X : S, cross (𝟙 X) ≅ 𝟭 (obj X)) ×
        (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f),
      IsAdjointTriple obj pull push cross adj adjCross d.1 d.2.1 pushId pushComp d.2.2.1
        d.2.2.2 := by
  let T := ofPush obj pull push cross adj adjCross pushId pushComp push_assoc push_id_comp
    push_comp_id
  refine ⟨⟨T.pullId, T.pullComp, T.crossId, T.crossComp⟩, T.isAdjointTriple, ?_⟩
  rintro ⟨pullId, pullComp, crossId, crossComp⟩ h
  let T' := ofIsAdjointTriple h
  refine Prod.ext (funext fun X ↦ ?_) (Prod.ext ?_ (Prod.ext (funext fun X ↦ ?_) ?_))
  · exact (PullPushData.pullId_eq T'.toPullPushData X).trans
      (PullPushData.pullId_eq T.toPullPushData X).symm
  · funext X Y Z f g
    exact (PullPushData.pullComp_eq T'.toPullPushData f g).trans
      (PullPushData.pullComp_eq T.toPullPushData f g).symm
  · exact (T'.crossId_eq X).trans (T.crossId_eq X).symm
  · funext X Y Z f g
    exact (T'.crossComp_eq f g).trans (T.crossComp_eq f g).symm

set_option linter.checkUnivs false in
/-- **Remark 7.23 (2)** (`rem:abstract_nonsense_for_base_change2`), in terms of morphisms: let
`(^*, _*)` be an adjoint pair of pseudofunctors, and let functors `f^×`, adjunctions `f_* ⊣ f^×` and
unit and composition isomorphisms of `^×` be given.  They form an adjoint triple if and only if
`^×` is a contravariant pseudofunctor and the isomorphisms `(gf)_* ≅ g_* f_*` and
`f^× g^× ≅ (gf)^×` are conjugate: the bijections `Hom(f_* C, D) ≃ Hom(C, f^× D)` carry composition
with the one to composition with the other; and likewise for the unit isomorphisms. -/
@[paper GL26 "rem:abstract_nonsense_for_base_change2" "on morphisms"]
theorem isAdjointTriple_iff (P : PullPushData.{v, u, v₁, u₁} S)
    (cross : ∀ {X Y : S}, (X ⟶ Y) → P.obj Y ⥤ P.obj X)
    (adjCross : ∀ {X Y : S} (f : X ⟶ Y), P.push f ⊣ cross f)
    (crossId : ∀ X : S, cross (𝟙 X) ≅ 𝟭 (P.obj X))
    (crossComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f) :
    IsAdjointTriple P.obj P.pull P.push cross P.adj adjCross P.pullId P.pullComp P.pushId
        P.pushComp crossId crossComp ↔
      ((∀ {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z),
          (crossComp (a ≫ b) c).hom ≫ whiskerLeft (cross c) (crossComp a b).hom =
            eqToHom (by rw [Category.assoc]) ≫ (crossComp a (b ≫ c)).hom ≫
              whiskerRight (crossComp b c).hom (cross a) ≫
                (Functor.associator (cross c) (cross b) (cross a)).hom) ∧
        (∀ {X Y : S} (f : X ⟶ Y),
          (crossComp (𝟙 X) f).hom ≫ whiskerLeft (cross f) (crossId X).hom =
            eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (cross f)).inv) ∧
        ∀ {X Y : S} (f : X ⟶ Y),
          (crossComp f (𝟙 Y)).hom ≫ whiskerRight (crossId Y).hom (cross f) =
            eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (cross f)).inv) ∧
      (∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) (C : P.obj X) (D : P.obj Z)
          (u : (P.push g).obj ((P.push f).obj C) ⟶ D),
          (adjCross (f ≫ g)).homEquiv C D ((P.pushComp f g).hom.app C ≫ u) =
            (adjCross f).homEquiv _ _ ((adjCross g).homEquiv _ _ u) ≫
              (crossComp f g).inv.app D) ∧
        ∀ (X : S) (C D : P.obj X) (u : C ⟶ D),
          (adjCross (𝟙 X)).homEquiv C D ((P.pushId X).hom.app C ≫ u) =
            u ≫ (crossId X).inv.app D := by
  have hc {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) := conjugateEquiv_eq_iff_homEquiv
    ((adjCross f).comp (adjCross g)) (adjCross (f ≫ g)) (P.pushComp f g).hom (crossComp f g).inv
  have hi (X : S) := conjugateEquiv_eq_iff_homEquiv Adjunction.id (adjCross (𝟙 X))
    (P.pushId X).hom (crossId X).inv
  have hid {X : S} {C D : P.obj X} (u : C ⟶ D) : Adjunction.id.homEquiv C D u = u :=
    (Adjunction.homEquiv_unit ..).trans (Category.id_comp u)
  constructor
  · intro h
    let T := ofIsAdjointTriple h
    refine ⟨⟨T.cross_assoc, T.cross_id_comp, T.cross_comp_id⟩, fun f g C D u ↦ ?_,
      fun X C D u ↦ ?_⟩
    · simpa [Adjunction.comp_homEquiv] using (hc f g).1 (h.conjCross_comp f g) C D u
    · exact ((hi X).1 (h.conjCross_id X) C D u).trans (congrArg (· ≫ _) (hid u))
  · rintro ⟨-, h₁, h₂⟩
    exact
      { pull_assoc := P.pull_assoc, pull_id_comp := P.pull_id_comp, pull_comp_id := P.pull_comp_id
        push_assoc := P.push_assoc, push_id_comp := P.push_id_comp, push_comp_id := P.push_comp_id
        conj_comp := P.conj_comp, conj_id := P.conj_id
        conjCross_comp := fun f g ↦ (hc f g).2 fun C D u ↦ by
          simpa [Adjunction.comp_homEquiv] using h₁ f g C D u
        conjCross_id := fun X ↦ (hi X).2 fun C D u ↦ by
          exact (h₂ X C D u).trans (congrArg (· ≫ _) (hid u).symm) }

end AdjointTriple

section Example

variable (S) (C : Type u₁) [Category.{v₁} C]

/-- **Non-vacuity of `AdjointTriple.ofPull`**: it applies to the data of `constAdjointTriple`, the
constant pseudofunctor `^*` with all adjunctions `Adjunction.id`, and recovers the composition
isomorphisms of `_*` of `constAdjointTriple`. -/
example {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    let P : PullPseudofunctor.{v, u, v₁, u₁} S :=
      { obj _ := C
        pull _ := 𝟭 C
        push _ := 𝟭 C
        adj _ := Adjunction.id
        pullId _ := Iso.refl _
        pullComp _ _ := (Functor.leftUnitor (𝟭 C)).symm
        pull_assoc _ _ _ := by ext; simp
        pull_id_comp _ := by ext; simp
        pull_comp_id _ := by ext; simp }
    (AdjointTriple.ofPull P (fun _ ↦ 𝟭 C) (fun _ ↦ Adjunction.id)).pushComp f g =
      (constAdjointTriple S C).pushComp f g :=
  (PullPushData.pushComp_eq _ f g).trans
    (PullPushData.pushComp_eq (constAdjointTriple S C).toPullPushData f g).symm

end Example

set_option linter.checkUnivs false in
/-- **Remark 7.23 (4)** (`rem:abstract_nonsense_for_base_change4`), for the data of an adjoint
triple: if `(^*, _*, ^×)` with its adjunctions and structure isomorphisms is an adjoint triple of
pseudofunctors, so is `((^×)ᵒᵖ, (_*)ᵒᵖ, (^*)ᵒᵖ)` with the opposite adjunctions and the opposites of
the inverse isomorphisms (`AdjointTriple.dual`). -/
@[paper GL26 "rem:abstract_nonsense_for_base_change4" "on the data"]
theorem IsAdjointTriple.dual {obj : S → Type u₁} [∀ X, Category.{v₁} (obj X)]
    {pull : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X} {push : ∀ {X Y : S}, (X ⟶ Y) → obj X ⥤ obj Y}
    {cross : ∀ {X Y : S}, (X ⟶ Y) → obj Y ⥤ obj X}
    {adj : ∀ {X Y : S} (f : X ⟶ Y), pull f ⊣ push f}
    {adjCross : ∀ {X Y : S} (f : X ⟶ Y), push f ⊣ cross f}
    {pullId : ∀ X : S, pull (𝟙 X) ≅ 𝟭 (obj X)}
    {pullComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), pull (f ≫ g) ≅ pull g ⋙ pull f}
    {pushId : ∀ X : S, push (𝟙 X) ≅ 𝟭 (obj X)}
    {pushComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), push (f ≫ g) ≅ push f ⋙ push g}
    {crossId : ∀ X : S, cross (𝟙 X) ≅ 𝟭 (obj X)}
    {crossComp : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), cross (f ≫ g) ≅ cross g ⋙ cross f}
    (h : IsAdjointTriple obj pull push cross adj adjCross pullId pullComp pushId pushComp
      crossId crossComp) :
    IsAdjointTriple (fun X ↦ (obj X)ᵒᵖ) (fun f ↦ (cross f).op) (fun f ↦ (push f).op)
      (fun f ↦ (pull f).op) (fun f ↦ (adjCross f).op) (fun f ↦ (adj f).op)
      (fun X ↦ (NatIso.op (crossId X)).symm) (fun f g ↦ (NatIso.op (crossComp f g)).symm)
      (fun X ↦ (NatIso.op (pushId X)).symm) (fun f g ↦ (NatIso.op (pushComp f g)).symm)
      (fun X ↦ (NatIso.op (pullId X)).symm) (fun f g ↦ (NatIso.op (pullComp f g)).symm) :=
  (AdjointTriple.ofIsAdjointTriple h).dual.isAdjointTriple

end FourierMukai.CategoricalPreliminaries
