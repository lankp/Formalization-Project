/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Categories.Adjunction.Opposites
public import TriangulatedCategories.Mates.BaseChange

/-!
# Adjoint triples of pseudofunctors

[GL26, Remark 7.23 (2)–(4), (6)]: an adjoint triple of pseudofunctors `(^*, _*, ^×)` on a category
`S`, the pseudofunctor axioms of `^×`, the dual triple `(^⋆, _⋆, ^+)` obtained by passing to
opposite categories, and the behaviour of the base change maps `θ`, `ξ`, `β` of Lemma-Definitions
7.13–7.15 under this duality.

## Main definitions

* `DCAG.CategoricalPreliminaries.AdjointTriple`: an adjoint triple of pseudofunctors (Remark
  7.23 (2), (3)).
* `DCAG.CategoricalPreliminaries.AdjointTriple.dual`: the dual triple (Remark 7.23 (4)).
* `DCAG.CategoricalPreliminaries.constAdjointTriple`: the constant adjoint triple, all
  functors the identity of a category (non-vacuity).

## Main results

* `AdjointTriple.cross_assoc`, `AdjointTriple.cross_id_comp`, `AdjointTriple.cross_comp_id`: `^×` is
  a pseudofunctor.
* `AdjointTriple.dual_theta`, `AdjointTriple.dual_xi`, `AdjointTriple.dual_beta`: under duality
  `θ` and `ξ` are exchanged and `β` is self-dual, after transposing the square (Remark 7.23 (6)).

## Implementation notes

Mathlib's form of an adjoint pair of pseudofunctors is a pseudofunctor `LocallyDiscrete Sᵒᵖ ⥤ᵖ Adj
Cat`; the triple is built on the library's `PullPushData`, which writes the functors without the
`Cat.Hom` wrappers of Mathlib's `Cat` (see its docstring), so that `θ`, `ξ`, `β` are the maps of
Lemma-Definitions 7.13–7.15.  The pseudofunctor axioms of `^×` are not fields: they follow from
those of `_*` by conjugacy ([Lipman, (3.6.8.1)]).

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* J. Lipman, *Notes on derived functors and Grothendieck duality*, 2009, §3.6.
-/

@[expose] public section

open CategoryTheory Functor

universe v u v₁ u₁

namespace DCAG.CategoricalPreliminaries

variable {S : Type u} [Category.{v} S]

namespace PullPushData

variable (P : PullPushData.{v, u, v₁, u₁} S)

/-- The associativity of `push` (`push_assoc`) for the inverse isomorphisms. -/
theorem push_assoc_inv {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (Functor.associator (P.push a) (P.push b) (P.push c)).inv ≫
        whiskerRight (P.pushComp a b).inv (P.push c) ≫ (P.pushComp (a ≫ b) c).inv =
      whiskerLeft (P.push a) (P.pushComp b c).inv ≫ (P.pushComp a (b ≫ c)).inv ≫
        eqToHom (by rw [Category.assoc]) := by
  rw [← cancel_epi ((P.pushComp (a ≫ b) c).hom ≫ whiskerRight (P.pushComp a b).hom (P.push c) ≫
    (Functor.associator (P.push a) (P.push b) (P.push c)).hom)]
  conv_rhs => rw [P.push_assoc]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← whiskerRight_comp_assoc, Iso.hom_inv_id,
    whiskerLeft_id', whiskerRight_id', Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_trans,
    eqToHom_refl]

/-- The left unitality of `push` (`push_id_comp`) for the inverse isomorphisms. -/
theorem push_id_comp_inv {X Y : S} (f : X ⟶ Y) :
    whiskerRight (P.pushId X).inv (P.push f) ≫ (P.pushComp (𝟙 X) f).inv =
      (Functor.leftUnitor (P.push f)).hom ≫ eqToHom (by rw [Category.id_comp]) := by
  rw [← cancel_epi ((P.pushComp (𝟙 X) f).hom ≫ whiskerRight (P.pushId X).hom (P.push f))]
  conv_rhs => rw [P.push_id_comp f]
  simp [← whiskerRight_comp_assoc]

/-- The right unitality of `push` (`push_comp_id`) for the inverse isomorphisms. -/
theorem push_comp_id_inv {X Y : S} (f : X ⟶ Y) :
    whiskerLeft (P.push f) (P.pushId Y).inv ≫ (P.pushComp f (𝟙 Y)).inv =
      (Functor.rightUnitor (P.push f)).hom ≫ eqToHom (by rw [Category.comp_id]) := by
  rw [← cancel_epi ((P.pushComp f (𝟙 Y)).hom ≫ whiskerLeft (P.push f) (P.pushId Y).hom)]
  conv_rhs => rw [P.push_comp_id f]
  simp [← whiskerLeft_comp_assoc]

end PullPushData

/-- **Remark 7.23 (2), (3)** (`rem:abstract_nonsense_for_base_change2`,
`rem:abstract_nonsense_for_base_change3`): an **adjoint triple of pseudofunctors**
`(^*, _*, ^×)` on `S`: an adjoint pair `(^*, _*)` (`PullPushData`, Remark 7.23 (1)), a
contravariant `^×` with values `f^×`, unit and composition isomorphisms, and adjunctions
`f_* ⊣ f^×` whose structure isomorphisms are conjugate to those of `_*` (Remark 7.23 (2) (iii)).
The pseudofunctor axioms of `^×` follow (`cross_assoc`, `cross_id_comp`, `cross_comp_id`).
Mathlib's form of an adjoint pair is a pseudofunctor into `Adj Cat`; `PullPushData` is used for
the reason given in its docstring.  The existence and uniqueness statement of Remark 7.23 (3)
([Lipman, (3.6.8.1)]) is not part of this declaration.

Source statement (2): "A pair $(_{\ast},\, ^{\times})$ with $_{\ast}$ and $^{\times}$
respectively a covariant and contravariant pseudofunctor on $\mathbf{S}$ is said to be adjoint if:
(i) $\mathbf{X}_{\ast}=\mathbf{X}^{\times}$ for all objects $X$ in $\mathbf{S}$.  (ii) For every
$f\colon X\to Y$ in $\mathbf{S}$ there are bifunctorial isomorphisms
$\operatorname{Hom}_{\mathbf{Y}_{\ast}}(f_\ast C,D) \cong
\operatorname{Hom}_{\mathbf{X}^{\times}}(C, f^\times D)$ ($C\in \mathbf{X}_{\ast}$,
$D\in \mathbf{Y}^{\times}$), i.e. the functor $f_\ast\colon \mathbf{X}_{\ast}\to
\mathbf{Y}_{\ast}$ is left adjoint to $f^\times\colon \mathbf{Y}^{\times}\to
\mathbf{X}^{\times}$.  (iii) The isomorphisms $(gf)_\ast\to g_\ast f_\ast$ and
$f^\times g^\times\to (gf)^\times$ are conjugate to each other."

Source statement (3): "Define an adjoint triple of pseudofunctors on a category $\mathbf{S}$ is a
triple $(^{\ast},\, _{\ast},\, ^{\times})$ such that: (a) $^{\ast}$ and $^{\times}$ are
contravariant pseudofunctors on $\mathbf{S}$.  (b) $_{\ast}$ is a covariant pseudofunctor on
$\mathbf{S}$.  (c) $(^{\ast},\, _{\ast})$ and $(_{\ast},\, ^{\times})$ are adjoint pairs of
pseudofunctors on $\mathbf{S}$ in the senses (1) and (2), respectively." -/
@[paper GL26 "rem:abstract_nonsense_for_base_change2",
  paper GL26 "rem:abstract_nonsense_for_base_change3"]
structure AdjointTriple (S : Type u) [Category.{v} S] extends PullPushData.{v, u, v₁, u₁} S where
  /-- The contravariant pseudofunctor `^×`: `f^× : Y^× ⥤ X^×`. -/
  cross {X Y : S} (f : X ⟶ Y) : obj Y ⥤ obj X
  /-- The adjunction `f_* ⊣ f^×` (Remark 7.23 (2) (ii)). -/
  adjCross {X Y : S} (f : X ⟶ Y) : push f ⊣ cross f
  /-- The unit isomorphism `id^× ≅ id`. -/
  crossId (X : S) : cross (𝟙 X) ≅ 𝟭 (obj X)
  /-- The composition isomorphism `(f ≫ g)^× ≅ f^× g^×` (Mathlib: `cross g ⋙ cross f`). -/
  crossComp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) : cross (f ≫ g) ≅ cross g ⋙ cross f
  /-- Remark 7.23 (2) (iii): `(f ≫ g)_* ≅ g_* f_*` and `f^× g^× ≅ (f ≫ g)^×` are conjugate. -/
  conjCross_comp {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv ((adjCross f).comp (adjCross g)) (adjCross (f ≫ g)) (pushComp f g).hom =
      (crossComp f g).inv
  /-- The unit isomorphisms of `_*` and `^×` are conjugate. -/
  conjCross_id (X : S) : conjugateEquiv Adjunction.id (adjCross (𝟙 X)) (pushId X).hom =
    (crossId X).inv

namespace AdjointTriple

variable (T : AdjointTriple.{v, u, v₁, u₁} S)

/-- The conjugacy `conjCross_comp` for the inverse isomorphisms. -/
lemma conjCross_comp_inv {X Y Z : S} (f : X ⟶ Y) (g : Y ⟶ Z) :
    conjugateEquiv (T.adjCross (f ≫ g)) ((T.adjCross f).comp (T.adjCross g))
      (T.pushComp f g).inv = (T.crossComp f g).hom :=
  Adjunction.conjugateEquiv_inv_eq_hom _ _ (T.conjCross_comp f g)

/-- The conjugacy `conjCross_id` for the inverse isomorphisms. -/
lemma conjCross_id_inv (X : S) :
    conjugateEquiv (T.adjCross (𝟙 X)) Adjunction.id (T.pushId X).inv = (T.crossId X).hom :=
  Adjunction.conjugateEquiv_inv_eq_hom _ _ (T.conjCross_id X)

/-- An `eqToHom` between pushforwards along equal morphisms is conjugate to the `eqToHom`
between the `^×`. -/
lemma conjCross_eqToHom {X Y : S} {k₁ k₂ : X ⟶ Y} (e : k₁ = k₂) :
    conjugateEquiv (T.adjCross k₁) (T.adjCross k₂) (eqToHom (by rw [e])) =
      eqToHom (by rw [e]) :=
  Adjunction.conjugateEquiv_eqToHom T.adjCross e.symm

/-- **Remark 7.23 (2), (3)**: the associativity of the pseudofunctor `^×`, in the form of
`PullPushData.pull_assoc`; it is the conjugate of `push_assoc`. -/
theorem cross_assoc {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    (T.crossComp (a ≫ b) c).hom ≫ whiskerLeft (T.cross c) (T.crossComp a b).hom =
      eqToHom (by rw [Category.assoc]) ≫ (T.crossComp a (b ≫ c)).hom ≫
        whiskerRight (T.crossComp b c).hom (T.cross a) ≫
          (Functor.associator (T.cross c) (T.cross b) (T.cross a)).hom := by
  rw [← T.conjCross_comp_inv, ← T.conjCross_comp_inv, ← T.conjCross_comp_inv,
    ← T.conjCross_comp_inv, ← conjugateEquiv_whiskerRight, ← conjugateEquiv_whiskerLeft,
    ← conjugateEquiv_associator_hom, ← T.conjCross_eqToHom (Category.assoc a b c),
    conjugateEquiv_comp, conjugateEquiv_comp, conjugateEquiv_comp, conjugateEquiv_comp]
  congr 1
  rw [← cancel_epi (whiskerRight (T.pushComp a b).hom (T.push c)),
    ← cancel_epi (T.pushComp (a ≫ b) c).hom]
  simp only [← whiskerRight_comp_assoc, Iso.hom_inv_id, whiskerRight_id', Category.id_comp,
    Iso.hom_inv_id, Category.assoc]
  rw [reassoc_of% (T.push_assoc a b c), ← whiskerLeft_comp_assoc, Iso.hom_inv_id,
    whiskerLeft_id', Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_trans, eqToHom_refl]

/-- **Remark 7.23 (2), (3)**: the left unitality of the pseudofunctor `^×`, in the form of
`PullPushData.pull_id_comp`; it is the conjugate of `push_id_comp`. -/
theorem cross_id_comp {X Y : S} (f : X ⟶ Y) :
    (T.crossComp (𝟙 X) f).hom ≫ whiskerLeft (T.cross f) (T.crossId X).hom =
      eqToHom (by rw [Category.id_comp]) ≫ (Functor.rightUnitor (T.cross f)).inv := by
  rw [← T.conjCross_comp_inv, ← T.conjCross_id_inv, ← conjugateEquiv_whiskerRight,
    ← conjugateEquiv_leftUnitor_hom, ← T.conjCross_eqToHom (Category.id_comp f),
    conjugateEquiv_comp, conjugateEquiv_comp]
  congr 1
  rw [← cancel_epi (whiskerRight (T.pushId X).hom (T.push f)),
    ← cancel_epi (T.pushComp (𝟙 X) f).hom]
  simp only [← whiskerRight_comp_assoc, Iso.hom_inv_id, whiskerRight_id', Category.id_comp,
    Iso.hom_inv_id]
  rw [reassoc_of% (T.push_id_comp f), Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]

/-- **Remark 7.23 (2), (3)**: the right unitality of the pseudofunctor `^×`, in the form of
`PullPushData.pull_comp_id`; it is the conjugate of `push_comp_id`. -/
theorem cross_comp_id {X Y : S} (f : X ⟶ Y) :
    (T.crossComp f (𝟙 Y)).hom ≫ whiskerRight (T.crossId Y).hom (T.cross f) =
      eqToHom (by rw [Category.comp_id]) ≫ (Functor.leftUnitor (T.cross f)).inv := by
  rw [← T.conjCross_comp_inv, ← T.conjCross_id_inv, ← conjugateEquiv_whiskerLeft,
    ← conjugateEquiv_rightUnitor_hom, ← T.conjCross_eqToHom (Category.comp_id f),
    conjugateEquiv_comp, conjugateEquiv_comp]
  congr 1
  rw [← cancel_epi (whiskerLeft (T.push f) (T.pushId Y).hom),
    ← cancel_epi (T.pushComp f (𝟙 Y)).hom]
  simp only [← whiskerLeft_comp_assoc, Iso.hom_inv_id, whiskerLeft_id', Category.id_comp,
    Iso.hom_inv_id]
  rw [reassoc_of% (T.push_comp_id f), Iso.inv_hom_id_assoc, eqToHom_trans, eqToHom_refl]

/-- `cross_assoc` for the inverse isomorphisms. -/
theorem cross_assoc_inv {W X Y Z : S} (a : W ⟶ X) (b : X ⟶ Y) (c : Y ⟶ Z) :
    whiskerLeft (T.cross c) (T.crossComp a b).inv ≫ (T.crossComp (a ≫ b) c).inv =
      (Functor.associator (T.cross c) (T.cross b) (T.cross a)).inv ≫
        whiskerRight (T.crossComp b c).inv (T.cross a) ≫ (T.crossComp a (b ≫ c)).inv ≫
          eqToHom (by rw [Category.assoc]) := by
  rw [← cancel_epi ((T.crossComp (a ≫ b) c).hom ≫ whiskerLeft (T.cross c) (T.crossComp a b).hom)]
  conv_rhs => rw [T.cross_assoc]
  simp only [Category.assoc, ← whiskerLeft_comp_assoc, ← whiskerRight_comp_assoc, Iso.hom_inv_id,
    whiskerLeft_id', whiskerRight_id', Category.id_comp, Iso.hom_inv_id_assoc, eqToHom_trans,
    eqToHom_refl]

/-- `cross_id_comp` for the inverse isomorphisms. -/
theorem cross_id_comp_inv {X Y : S} (f : X ⟶ Y) :
    whiskerLeft (T.cross f) (T.crossId X).inv ≫ (T.crossComp (𝟙 X) f).inv =
      (Functor.rightUnitor (T.cross f)).hom ≫ eqToHom (by rw [Category.id_comp]) := by
  rw [← cancel_epi ((T.crossComp (𝟙 X) f).hom ≫ whiskerLeft (T.cross f) (T.crossId X).hom)]
  conv_rhs => rw [T.cross_id_comp f]
  simp [← whiskerLeft_comp_assoc]

/-- `cross_comp_id` for the inverse isomorphisms. -/
theorem cross_comp_id_inv {X Y : S} (f : X ⟶ Y) :
    whiskerRight (T.crossId Y).inv (T.cross f) ≫ (T.crossComp f (𝟙 Y)).inv =
      (Functor.leftUnitor (T.cross f)).hom ≫ eqToHom (by rw [Category.comp_id]) := by
  rw [← cancel_epi ((T.crossComp f (𝟙 Y)).hom ≫ whiskerRight (T.crossId Y).hom (T.cross f))]
  conv_rhs => rw [T.cross_comp_id f]
  simp [← whiskerRight_comp_assoc]

/-- Conjugate natural transformations are conjugate in the opposite categories. -/
private lemma conjugateEquiv_op_eq_op {C D : Type*} [Category* C] [Category* D] {L₁ L₂ : C ⥤ D}
    {R₁ R₂ : D ⥤ C} (adj₁ : L₁ ⊣ R₁) (adj₂ : L₂ ⊣ R₂) {α : L₂ ⟶ L₁} {β : R₁ ⟶ R₂}
    (h : conjugateEquiv adj₁ adj₂ α = β) :
    conjugateEquiv adj₁.op adj₂.op (NatTrans.op β) = NatTrans.op α :=
  h ▸ conjugateEquiv_op _ _ _

/-- The same for the conjugate with respect to a composite of adjunctions. -/
private lemma conjugateEquiv_comp_op_eq_op {C D E : Type*} [Category* C] [Category* D] [Category* E]
    {L₁ : C ⥤ D} {R₁ : D ⥤ C} {L₂ : D ⥤ E} {R₂ : E ⥤ D} {L : C ⥤ E} {R : E ⥤ C} (adj₁ : L₁ ⊣ R₁)
    (adj₂ : L₂ ⊣ R₂) (adj : L ⊣ R) {α : L ⟶ L₁ ⋙ L₂} {β : R₂ ⋙ R₁ ⟶ R}
    (h : conjugateEquiv (adj₁.comp adj₂) adj α = β) :
    conjugateEquiv (adj₂.op.comp adj₁.op) adj.op (NatTrans.op β) = NatTrans.op α := by
  rw [← Adjunction.comp_op]
  exact conjugateEquiv_op_eq_op _ _ h

/-- The same for the conjugate with respect to the identity adjunction. -/
private lemma conjugateEquiv_id_op_eq_op {C : Type*} [Category* C] {L R : C ⥤ C} (adj : L ⊣ R)
    {α : L ⟶ 𝟭 C} {β : 𝟭 C ⟶ R} (h : conjugateEquiv Adjunction.id adj α = β) :
    conjugateEquiv Adjunction.id adj.op (NatTrans.op β) = NatTrans.op α := by
  rw [← Adjunction.id_op]
  exact conjugateEquiv_op_eq_op _ _ h

/-- **Remark 7.23 (4)** (`rem:abstract_nonsense_for_base_change4`), the duality principle: the dual
adjoint triple `(^⋆, _⋆, ^+)` of `(^*, _*, ^×)`, with `X^⋆ = X_⋆ = X^+ = (X^×)ᵒᵖ`,
`f^⋆ = (f^×)ᵒᵖ`, `f_⋆ = (f_*)ᵒᵖ`, `f^+ = (f^*)ᵒᵖ`, the adjunctions `f^⋆ ⊣ f_⋆` and `f_⋆ ⊣ f^+` the
opposites of `f_* ⊣ f^×` and `f^* ⊣ f_*`, and the structure isomorphisms the opposites of the
inverses of those of `^×`, `_*`, `^*`.  Its conjugacy conditions are those of `(^*, _*, ^×)` read
along `op` (`CategoryTheory.conjugateEquiv_op`).  The "duality principle" sentence of the remark is
commentary; its content is `dual_theta`, `dual_xi`, `dual_beta`.  It is reducible so that the
categories `T.dual.obj X` are seen as the opposite categories by instance search.

Source statement: "Given an adjoint triple of pseudofunctors $(^{\ast},\, _{\ast},\, ^{\times})$ on
$\mathbf{S}$, we define another adjoint triple of pseudofunctors $(^{\star},\, _{\star},\, ^{+})$
on $\mathbf{S}$ in the following way:
$\mathbf{X}^{\star}:=(\mathbf{X}^{\times})^{\operatorname{op}}$,
$\mathbf{X}_{\star}:=(\mathbf{X}_{\ast})^{\operatorname{op}}$,
$\mathbf{X}^{+}:=(\mathbf{X}^{\ast})^{\operatorname{op}}$, for objects $X\in\mathbf{S}$, and
$f^\star:=(f^\times)^{\operatorname{op}}\colon (\mathbf{Y}^{\times})^{\operatorname{op}}\to
(\mathbf{X}^{\times})^{\operatorname{op}}$,
$f_\star:=(f_\ast)^{\operatorname{op}}\colon (\mathbf{X}_{\ast})^{\operatorname{op}}\to
(\mathbf{Y}_{\ast})^{\operatorname{op}}$,
$f^+:=(f^\ast)^{\operatorname{op}}\colon (\mathbf{Y}^{\ast})^{\operatorname{op}}\to
(\mathbf{X}^{\ast})^{\operatorname{op}}$, for each map $f\colon X\to Y$ in $\mathbf{S}$." -/
@[reducible, paper GL26 "rem:abstract_nonsense_for_base_change4"]
def dual : AdjointTriple.{v, u, v₁, u₁} S where
  obj X := (T.obj X)ᵒᵖ
  pull f := (T.cross f).op
  push f := (T.push f).op
  adj f := (T.adjCross f).op
  pullId X := (NatIso.op (T.crossId X)).symm
  pullComp f g := (NatIso.op (T.crossComp f g)).symm
  pushId X := (NatIso.op (T.pushId X)).symm
  pushComp f g := (NatIso.op (T.pushComp f g)).symm
  pull_assoc a b c := by ext X; simpa using congr_app (T.cross_assoc_inv a b c) X.unop
  pull_id_comp f := by ext X; simpa using congr_app (T.cross_id_comp_inv f) X.unop
  pull_comp_id f := by ext X; simpa using congr_app (T.cross_comp_id_inv f) X.unop
  push_assoc a b c := by ext X; simpa using congr_app (T.push_assoc_inv a b c) X.unop
  push_id_comp f := by ext X; simpa using congr_app (T.push_id_comp_inv f) X.unop
  push_comp_id f := by ext X; simpa using congr_app (T.push_comp_id_inv f) X.unop
  conj_comp f g := by exact (conjugateEquiv_comp_op_eq_op _ _ _ (T.conjCross_comp f g) :)
  conj_id X := by exact (conjugateEquiv_id_op_eq_op _ (T.conjCross_id X) :)
  cross f := (T.pull f).op
  adjCross f := (T.adj f).op
  crossId X := (NatIso.op (T.pullId X)).symm
  crossComp f g := (NatIso.op (T.pullComp f g)).symm
  conjCross_comp f g := by exact (conjugateEquiv_comp_op_eq_op _ _ _ (T.conj_comp f g) :)
  conjCross_id X := by exact (conjugateEquiv_id_op_eq_op _ (T.conj_id X) :)

variable {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- The mate of `ξ` of the transposed square, with respect to `p_* ⊣ p^×` and
`p'_* ⊣ p'^×`, is the pseudofunctoriality comparison of `^×`. -/
private theorem mateEquiv_xi_flip (sq : CommSq p' q' q p) :
    mateEquiv (T.adjCross p) (T.adjCross p') (T.xi sq.flip (T.adjCross q) (T.adjCross q')) =
      (T.crossComp q' p).inv ≫ eqToHom (congrArg (fun k ↦ T.cross k) sq.w.symm) ≫
        (T.crossComp p' q).hom := by
  rw [PullPushData.xi_eq_mateEquiv_rho, iterated_mateEquiv_conjugateEquiv, PullPushData.rho_hom]
  rw [← conjugateEquiv_comp _ (T.adjCross (p' ≫ q)) _,
    ← conjugateEquiv_comp _ (T.adjCross (q' ≫ p)) _, T.conjCross_comp, T.conjCross_comp_inv,
    T.conjCross_eqToHom sq.w.symm, Category.assoc]

/-- The pseudofunctoriality isomorphism `λ_□` of the dual triple is the opposite of the composite
of the structure isomorphisms of `^×`. -/
theorem dual_lam_hom (sq : CommSq p' q' q p) :
    (T.dual.lam sq).hom = NatTrans.op ((T.crossComp q' p).inv ≫
      eqToHom (congrArg (fun k ↦ T.cross k) sq.w.symm) ≫ (T.crossComp p' q).hom) := by
  rw [PullPushData.lam_hom]
  simp [NatTrans.op_eqToHom]

/-- **Remark 7.23 (6)** (`rem:abstract_nonsense_for_base_change6`), `θ`: under duality `θ_□`
becomes `ξ` of the transposed square, after taking opposites.

Source statement: "Let $(^{\ast},\, _{\ast},\, ^{\times})$ be an adjoint triple of
pseudofunctors.  Then Lemma-Definitions 7.13, 7.14, 7.15 can be defined in this case.  Under
duality, (4), it happens that $\vartheta_\square$ and $\xi_\square$ get swapped, while
$\beta_\square$ is self-dual."  The square is transposed (`CommSq.flip`). -/
@[paper GL26 "rem:abstract_nonsense_for_base_change6" "theta"]
theorem dual_theta (sq : CommSq p' q' q p) :
    T.dual.theta sq = NatTrans.op (T.xi sq.flip (T.adjCross q) (T.adjCross q')) := by
  have h := mateEquiv_op (T.adjCross p) (T.adjCross p')
    (T.xi sq.flip (T.adjCross q) (T.adjCross q'))
  rw [T.mateEquiv_xi_flip sq] at h
  rwa [PullPushData.theta_eq_mateEquiv, dual_lam_hom]

/-- The pseudofunctoriality isomorphism `ρ_□` of the dual triple is the opposite of `ρ` of the
transposed square. -/
theorem dual_rho_hom (sq : CommSq p' q' q p) :
    (T.dual.rho sq).hom = NatTrans.op (T.rho sq.flip).hom := by
  rw [PullPushData.rho_hom, PullPushData.rho_hom]
  simp [NatTrans.op_eqToHom]

/-- **Remark 7.23 (6)** (`rem:abstract_nonsense_for_base_change6`), `ξ`: under duality `ξ_□`
(with respect to the adjunctions `f_⋆ ⊣ f^+` of the dual triple) becomes `θ` of the transposed
square, after taking opposites. -/
@[paper GL26 "rem:abstract_nonsense_for_base_change6" "xi"]
theorem dual_xi (sq : CommSq p' q' q p) :
    T.dual.xi sq (T.dual.adjCross p) (T.dual.adjCross p') = NatTrans.op (T.theta sq.flip) := by
  have h := mateEquiv_op (T.adj p') (T.adj p) (T.theta sq.flip)
  rw [T.mateEquiv_theta] at h
  rwa [PullPushData.xi_eq_mateEquiv_rho, dual_rho_hom]

/-- `θ` of the dual triple is invertible when `θ` of the transposed square is. -/
instance instIsIsoDualTheta (sq : CommSq p' q' q p) [IsIso (T.theta sq.flip)] :
    IsIso (T.dual.theta sq) := by
  rw [T.dual_theta sq]
  exact (NatIso.op (asIso (T.xi sq.flip (T.adjCross q) (T.adjCross q')))).isIso_hom

/-- `θ` of the dual triple is invertible exactly when `θ` of the transposed square is. -/
theorem isIso_dual_theta_iff (sq : CommSq p' q' q p) :
    IsIso (T.dual.theta sq) ↔ IsIso (T.theta sq.flip) := by
  refine ⟨fun h ↦ ?_, fun _ ↦ inferInstance⟩
  have hx : ∀ Y, IsIso ((T.xi sq.flip (T.adjCross q) (T.adjCross q')).app Y) := fun Y ↦ by
    have h₁ : IsIso ((T.dual.theta sq).app (Opposite.op Y)) := inferInstance
    have e : (T.dual.theta sq).app (Opposite.op Y) =
        ((T.xi sq.flip (T.adjCross q) (T.adjCross q')).app Y).op :=
      NatTrans.congr_app (T.dual_theta sq) (Opposite.op Y)
    rw [e] at h₁
    exact isIso_of_op _
  have : IsIso (conjugateEquiv ((T.adj p').comp (T.adjCross q')) ((T.adjCross q).comp (T.adj p))
      (T.theta sq.flip)) := by
    rw [← T.xi_eq_conjugateEquiv sq.flip (T.adjCross q) (T.adjCross q')]
    exact NatIso.isIso_of_isIso_app _
  exact conjugateEquiv_of_iso ((T.adj p').comp (T.adjCross q')) ((T.adjCross q).comp (T.adj p))
    (T.theta sq.flip)

/-- **Remark 7.23 (6)** (`rem:abstract_nonsense_for_base_change6`), `β`: `β_□` is self-dual: `β`
of the dual triple is the opposite of `β` of the transposed square. -/
@[paper GL26 "rem:abstract_nonsense_for_base_change6" "beta"]
theorem dual_beta (sq : CommSq p' q' q p) [IsIso (T.theta sq.flip)] :
    T.dual.beta sq (T.dual.adjCross p) (T.dual.adjCross p') =
      NatTrans.op (T.beta sq.flip (T.adjCross q) (T.adjCross q')) := by
  have h := mateEquiv_op (T.adj p) (T.adj p') (T.beta sq.flip (T.adjCross q) (T.adjCross q'))
  rw [T.mateEquiv_beta] at h
  have hi : inv (T.dual.theta sq) =
      NatTrans.op (inv (T.xi sq.flip (T.adjCross q) (T.adjCross q'))) := by
    simp only [T.dual_theta sq, inv_op]
  rwa [PullPushData.beta_eq_mateEquiv, hi]

end AdjointTriple

section Example

variable (S) (C : Type u₁) [Category.{v₁} C]

/-- **Non-vacuity of `AdjointTriple`**: the constant adjoint triple with value a category `C`, all
functors the identity of `C` and all adjunctions `Adjunction.id`. -/
@[simps cross adjCross crossId crossComp]
def constAdjointTriple : AdjointTriple.{v, u, v₁, u₁} S where
  toPullPushData := constPullPushData S C
  cross _ := 𝟭 C
  adjCross _ := Adjunction.id
  crossId _ := Iso.refl _
  crossComp _ _ := (Functor.leftUnitor (𝟭 C)).symm
  conjCross_comp f g := (constPullPushData S C).conj_comp f g
  conjCross_id _ := conjugateEquiv_id _

/-- For the dual of the constant adjoint triple, `θ` is invertible for every commutative square, so
the hypothesis of `AdjointTriple.dual_beta` is satisfiable. -/
example {X' X Z' Z : S} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}
    (sq : CommSq p' q' q p) : IsIso ((constAdjointTriple S C).dual.theta sq) :=
  have : IsIso ((constAdjointTriple S C).theta sq.flip) :=
    instConstPullPushDataIsIsoTheta S C sq.flip
  inferInstance

end Example

end DCAG.CategoricalPreliminaries
