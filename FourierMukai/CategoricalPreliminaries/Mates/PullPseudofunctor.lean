/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.CategoricalPreliminaries.Mates.BaseChange

/-!
# The pushforward pseudofunctor conjugate to a pullback pseudofunctor

A contravariant pseudofunctor `L(-)^*` on a category `S` (values, composition and unit
isomorphisms, associativity and the two unit laws), with adjunctions `Lf^* ⊣ Rf_*`, determines the
data `FourierMukai.CategoricalPreliminaries.PullPushData` of [GL26, §7.2]: the structure
isomorphisms of `R(-)_*` are *defined* as the conjugates of those of `L(-)^*`
(`R(f ≫ g)_* ≅ Rg_* Rf_*` is the conjugate of `L(f ≫ g)^* ≅ Lf^* Lg^*`, as in Stacks 0D6E), and the
pseudofunctor axioms of `R(-)_*` are *proved* from those of `L(-)^*` by conjugation (Mathlib's
`conjugateEquiv_comp`, `conjugateEquiv_whiskerLeft`, `conjugateEquiv_whiskerRight`,
`conjugateEquiv_associator_hom`, `conjugateEquiv_leftUnitor_hom`, `conjugateEquiv_rightUnitor_hom`).
The conjugacy of the two pseudofunctors ([GL26, Lemma 2.13], `lem:spacey_Lipman_Hashimoto`; Lipman
(3.6.2)) then holds by construction.  The file uses Mathlib alone.

## Main definitions

* `PullPseudofunctor.toPullPushData`: the `PullPushData S` of a pullback pseudofunctor with
  adjunctions `PullPseudofunctor S` (defined in `CategoricalPreliminaries/Defs.lean`).
* `PullPseudofunctor.toPullPushDataOfPushComp`: the same with given composition isomorphisms of
  `R(-)_*`.

## Main results

* `PullPseudofunctor.push_assoc`, `push_id_comp`, `push_comp_id`: the pseudofunctor axioms of
  the conjugate composition law of `R(-)_*`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks Project, Tag 0D6E](https://stacks.math.columbia.edu/tag/0D6E)
-/

@[expose] public noncomputable section

namespace FourierMukai.CategoricalPreliminaries

open CategoryTheory CategoryTheory.Functor

universe v u v₁ u₁

namespace PullPseudofunctor

variable {S : Type u} [Category.{v} S] (P : PullPseudofunctor.{v, u, v₁, u₁} S)

/-- `R(f ≫ g)_* ≅ Rg_* Rf_*` (Mathlib order `push f ⋙ push g`), *defined* as the conjugate of
`(pullComp f g)⁻¹`, i.e. the composition law of `R(-)_*` induced by uniqueness of adjoints
(Stacks 0D6E). -/
def pushComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : P.push (f ≫ g) ≅ P.push f ⋙ P.push g :=
  ((conjugateIsoEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g))) (P.pullComp f g)).symm

/-- `R(id)_* ≅ id`, the conjugate of `(pullId X)⁻¹`. -/
def pushId (X : S) : P.push (𝟙 X) ≅ 𝟭 (P.obj X) :=
  ((conjugateIsoEquiv Adjunction.id (P.adj (𝟙 X))) (P.pullId X)).symm

/-- The isomorphism from the pushforward along `f ≫ g` to the composite of the pushforwards is the
conjugate, under the adjunctions, of the inverse of the composition isomorphism of the pullbacks. -/
lemma pushComp_hom {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (P.pushComp f g).hom =
      conjugateEquiv (P.adj (f ≫ g)) ((P.adj g).comp (P.adj f)) (P.pullComp f g).inv := rfl

/-- The isomorphism from the composite of the pushforwards along `f` and `g` to the pushforward
along `f ≫ g` is the conjugate, under the adjunctions, of the composition isomorphism of the
pullbacks. -/
lemma pushComp_inv {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    (P.pushComp f g).inv =
      conjugateEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g)) (P.pullComp f g).hom := rfl

/-- The isomorphism from the pushforward along the identity to the identity functor is the
conjugate, under the adjunctions, of the inverse of the isomorphism from the pullback along the
identity to the identity functor. -/
lemma pushId_hom (X : S) :
    (P.pushId X).hom = conjugateEquiv (P.adj (𝟙 X)) Adjunction.id (P.pullId X).inv := rfl

/-- An `eqToHom` between pullbacks along equal morphisms is conjugate to the `eqToHom` between
the pushforwards. -/
lemma conj_eqToHom {X Y : S} {k₁ k₂ : X ⟶ Y} (e : k₁ = k₂) :
    conjugateEquiv (P.adj k₁) (P.adj k₂) (eqToHom (by rw [e])) = eqToHom (by rw [e]) :=
  Adjunction.conjugateEquiv_eqToHom P.adj e.symm

/-- Associativity of the conjugate composition law of `push`. -/
lemma push_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (P.pushComp (a ≫ b) c).hom ≫ whiskerRight (P.pushComp a b).hom (P.push c) ≫
        (Functor.associator (P.push a) (P.push b) (P.push c)).hom =
      eqToHom (by rw [Category.assoc]) ≫ (P.pushComp a (b ≫ c)).hom ≫
        whiskerLeft (P.push a) (P.pushComp b c).hom := by
  -- the pullback identity, in inverse form
  have key : (Functor.associator (P.pull c) (P.pull b) (P.pull a)).hom ≫
      whiskerLeft (P.pull c) (P.pullComp a b).inv ≫ (P.pullComp (a ≫ b) c).inv =
      whiskerRight (P.pullComp b c).inv (P.pull a) ≫ (P.pullComp a (b ≫ c)).inv ≫
        eqToHom (by rw [Category.assoc]) := by
    have h := P.pull_assoc a b c
    ext x
    have hx := congr_app h x
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
      eqToHom_app, Category.comp_id] at hx
    simp only [NatTrans.comp_app, whiskerLeft_app, whiskerRight_app, associator_hom_app,
      eqToHom_app, Category.id_comp]
    rw [← cancel_epi ((P.pullComp (a ≫ b) c).hom.app x ≫
      (P.pullComp a b).hom.app ((P.pull c).obj x))]
    conv_rhs => rw [← Category.assoc, hx]
    simp
  rw [P.pushComp_hom, P.pushComp_hom, P.pushComp_hom, P.pushComp_hom,
    ← conjugateEquiv_whiskerLeft (P.adj (a ≫ b)) ((P.adj b).comp (P.adj a)) (P.adj c),
    ← conjugateEquiv_whiskerRight (P.adj (b ≫ c)) ((P.adj c).comp (P.adj b)) (P.adj a),
    ← conjugateEquiv_associator_hom (P.adj c) (P.adj b) (P.adj a),
    conjugateEquiv_comp, conjugateEquiv_comp, ← P.conj_eqToHom (Category.assoc a b c),
    conjugateEquiv_comp, conjugateEquiv_comp]
  congr 1
  simp only [Category.assoc]
  exact key

/-- Left unitality of the conjugate composition law of `push`. -/
lemma push_id_comp {X Y : S} (f : X ⟶ Y) :
    (P.pushComp (𝟙 X) f).hom ≫ whiskerRight (P.pushId X).hom (P.push f) =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.leftUnitor (P.push f)).inv := by
  have key : whiskerLeft (P.pull f) (P.pullId X).inv ≫ (P.pullComp (𝟙 X) f).inv =
      (Functor.rightUnitor (P.pull f)).hom ≫ eqToHom (by rw [Category.id_comp]) := by
    have h := P.pull_id_comp f
    ext x
    have hx := congr_app h x
    simp only [NatTrans.comp_app, whiskerLeft_app, rightUnitor_inv_app, eqToHom_app,
      Category.comp_id] at hx
    simp only [NatTrans.comp_app, whiskerLeft_app, rightUnitor_hom_app, eqToHom_app]
    rw [← cancel_epi ((P.pullComp (𝟙 X) f).hom.app x ≫
      (P.pullId X).hom.app ((P.pull f).obj x))]
    conv_rhs => rw [hx]
    simp
  rw [P.pushComp_hom, P.pushId_hom,
    ← conjugateEquiv_whiskerLeft (P.adj (𝟙 X)) Adjunction.id (P.adj f),
    ← conjugateEquiv_rightUnitor_hom (P.adj f), ← P.conj_eqToHom (Category.id_comp f),
    conjugateEquiv_comp, conjugateEquiv_comp, key]

/-- Right unitality of the conjugate composition law of `push`. -/
lemma push_comp_id {X Y : S} (f : X ⟶ Y) :
    (P.pushComp f (𝟙 Y)).hom ≫ whiskerLeft (P.push f) (P.pushId Y).hom =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.rightUnitor (P.push f)).inv := by
  have key : whiskerRight (P.pullId Y).inv (P.pull f) ≫ (P.pullComp f (𝟙 Y)).inv =
      (Functor.leftUnitor (P.pull f)).hom ≫ eqToHom (by rw [Category.comp_id]) := by
    have h := P.pull_comp_id f
    ext x
    have hx := congr_app h x
    simp only [NatTrans.comp_app, whiskerRight_app, leftUnitor_inv_app, eqToHom_app,
      Category.comp_id] at hx
    simp only [NatTrans.comp_app, whiskerRight_app, leftUnitor_hom_app, eqToHom_app]
    rw [← cancel_epi ((P.pullComp f (𝟙 Y)).hom.app x ≫
      (P.pull f).map ((P.pullId Y).hom.app x))]
    conv_rhs => rw [hx]
    simp [← Functor.map_comp_assoc]
  rw [P.pushComp_hom, P.pushId_hom,
    ← conjugateEquiv_whiskerRight (P.adj (𝟙 Y)) Adjunction.id (P.adj f),
    ← conjugateEquiv_leftUnitor_hom (P.adj f), ← P.conj_eqToHom (Category.comp_id f),
    conjugateEquiv_comp, conjugateEquiv_comp, key]

set_option linter.checkUnivs false in
/-- **The `PullPushData` of a pullback pseudofunctor with adjunctions**: `pull`, `push`, `adj`,
`pullId`, `pullComp` are the given ones, `pushComp`, `pushId` the conjugate ones; the axioms of
`pull` are the given ones, those of `push` are `push_assoc`, `push_id_comp`, `push_comp_id`, and
the conjugacy axioms `conj_comp`, `conj_id` hold by definition.  An abbreviation, so that its
categories and functors reduce to those of `P` and the lemmas on `P` apply. -/
abbrev toPullPushData : PullPushData.{v, u, v₁, u₁} S where
  obj := P.obj
  pull := P.pull
  push := P.push
  adj := P.adj
  pullId := P.pullId
  pullComp := P.pullComp
  pushId := P.pushId
  pushComp := P.pushComp
  pull_assoc := P.pull_assoc
  pull_id_comp := P.pull_id_comp
  pull_comp_id := P.pull_comp_id
  push_assoc := P.push_assoc
  push_id_comp := P.push_id_comp
  push_comp_id := P.push_comp_id
  conj_comp _ _ := rfl
  conj_id _ := rfl

/-- The pullback functors of the pull-push data of a pseudofunctor are its pullback functors. -/
@[simp] lemma toPullPushData_pull {X Y : S} (f : X ⟶ Y) : P.toPullPushData.pull f = P.pull f := rfl

/-- The pushforward functors of the pull-push data of a pseudofunctor are its pushforward
functors. -/
@[simp] lemma toPullPushData_push {X Y : S} (f : X ⟶ Y) : P.toPullPushData.push f = P.push f := rfl

/-- The adjunctions of the pull-push data of a pseudofunctor are its adjunctions between pullback
and pushforward. -/
lemma toPullPushData_adj {X Y : S} (f : X ⟶ Y) : P.toPullPushData.adj f = P.adj f := rfl

/-- The composition isomorphisms of the pullbacks in the pull-push data of a pseudofunctor are those
of the pseudofunctor. -/
lemma toPullPushData_pullComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.toPullPushData.pullComp f g = P.pullComp f g := rfl

/-- The composition isomorphisms of the pushforwards in the pull-push data of a pseudofunctor are
those of the pseudofunctor. -/
lemma toPullPushData_pushComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.toPullPushData.pushComp f g = P.pushComp f g := rfl

/-- An isomorphism conjugate to `L(f ≫ g)^* ≅ Lf^* Lg^*` is `pushComp f g`. -/
theorem eq_pushComp {X Y Z : S} {f : X ⟶ Y} {g : Y ⟶ Z}
    {c : P.push (f ≫ g) ≅ P.push f ⋙ P.push g}
    (h : conjugateEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g)) (P.pullComp f g).hom = c.inv) :
    c = P.pushComp f g :=
  Iso.ext_inv h.symm

/-- The `PullPushData` of `P` with given isomorphisms `c f g : R(f ≫ g)_* ≅ Rg_* Rf_*` that are
associative and conjugate to `L(f ≫ g)^* ≅ Lf^* Lg^*`.  An abbreviation, so that its fields
reduce to those of `P`. -/
abbrev toPullPushDataOfPushComp
    (c : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z), P.push (f ≫ g) ≅ P.push f ⋙ P.push g)
    (hassoc : ∀ {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (d : Y ⟶ Z),
      (c (a ≫ b) d).hom ≫ whiskerRight (c a b).hom (P.push d) ≫
          (Functor.associator (P.push a) (P.push b) (P.push d)).hom =
        eqToHom (by rw [Category.assoc]) ≫ (c a (b ≫ d)).hom ≫
          whiskerLeft (P.push a) (c b d).hom)
    (hconj : ∀ {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z),
      conjugateEquiv ((P.adj g).comp (P.adj f)) (P.adj (f ≫ g)) (P.pullComp f g).hom =
        (c f g).inv) :
    PullPushData.{v, u, v₁, u₁} S :=
  { P.toPullPushData with
    pushComp := c
    push_assoc := hassoc
    push_id_comp := fun f ↦ by rw [P.eq_pushComp (hconj _ f)]; exact P.push_id_comp f
    push_comp_id := fun f ↦ by rw [P.eq_pushComp (hconj f _)]; exact P.push_comp_id f
    conj_comp := hconj }

end PullPseudofunctor

end FourierMukai.CategoricalPreliminaries
