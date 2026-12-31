/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.CategoryTheory.Yoneda

/-!
# Representing objects from adjunctions

Let $F \dashv G$ be an adjunction.  The object $G(Y)$ represents the presheaf
$X \mapsto \operatorname{Hom}(F(X), Y)$.  This file has the form of this statement for full
subcategories which $F$ preserves and $G$ need not preserve, and compares representing objects along
equivalences.

## Main definitions

* `CategoryTheory.Adjunction.representableByLift`: the restriction to full subcategories.
* `CategoryTheory.Functor.RepresentableBy.compAdjunction`: the composition with an adjunction.

## Main results

* `CategoryTheory.Functor.RepresentableBy.nonempty_iso_rightAdjoint_obj`: the comparison along
  equivalences.
-/

@[expose] public section

open CategoryTheory

namespace CategoryTheory

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']

/-- Let $F \dashv G$, and let $F$ map a full subcategory $P$ into a full subcategory $Q$.  If $Y$ is
in $Q$ and $G(Y)$ is in $P$, then $G(Y)$ represents $X \mapsto \operatorname{Hom}(F(X), Y)$ on
$P$. -/
def Adjunction.representableByLift {F : C ⥤ D} {G : D ⥤ C} (adj : F ⊣ G) {P : ObjectProperty C}
    {Q : ObjectProperty D} (hF : ∀ X : P.FullSubcategory, Q (F.obj X.obj)) (Y : Q.FullSubcategory)
    (hG : P (G.obj Y.obj)) :
    ((Q.lift (P.ι ⋙ F) hF).op ⋙ yoneda.obj Y).RepresentableBy ⟨G.obj Y.obj, hG⟩ where
  homEquiv {X} := P.fullyFaithfulι.homEquiv.trans ((adj.homEquiv _ _).symm.trans
    (Q.fullyFaithfulι.homEquiv (X := (Q.lift (P.ι ⋙ F) hF).obj X) (Y := Y)).symm)
  homEquiv_comp f g := by
    refine Q.ι.map_injective ?_
    exact adj.homEquiv_naturality_left_symm f.hom g.hom

/-- If $K$ represents $X \mapsto \operatorname{Hom}(F(X), G(Z))$ and $F' \dashv G$, then $K$
represents $X \mapsto \operatorname{Hom}(F'(F(X)), Z)$. -/
def Functor.RepresentableBy.compAdjunction {F : C ⥤ D} {F' : D ⥤ D'} {G : D' ⥤ D} (adj : F' ⊣ G)
    {Z : D'} {K : C} (r : (F.op ⋙ yoneda.obj (G.obj Z)).RepresentableBy K) :
    ((F ⋙ F').op ⋙ yoneda.obj Z).RepresentableBy K where
  homEquiv := r.homEquiv.trans (adj.homEquiv _ _).symm
  homEquiv_comp f g := by
    refine (congrArg (adj.homEquiv _ _).symm (r.homEquiv_comp f g)).trans ?_
    exact adj.homEquiv_naturality_left_symm (F.map f) (r.homEquiv g)

/-- Let $e_1$ be an equivalence and $e_2$ a fully faithful functor with
$e_2 \circ L \cong L' \circ e_1$, and let $L' \dashv R'$.  If $K$ represents
$X \mapsto \operatorname{Hom}(L(X), G)$, then $e_1(K) \cong R'(e_2(G))$. -/
theorem Functor.RepresentableBy.nonempty_iso_rightAdjoint_obj {L : C ⥤ D} {L' : C' ⥤ D'}
    {R' : D' ⥤ C'} (adj : L' ⊣ R') (e₁ : C ⥤ C') [e₁.IsEquivalence] {e₂ : D ⥤ D'}
    (h₂ : e₂.FullyFaithful) (α : L ⋙ e₂ ≅ e₁ ⋙ L') {G : D} {K : C}
    (r : (L.op ⋙ yoneda.obj G).RepresentableBy K) :
    Nonempty (e₁.obj K ≅ R'.obj (e₂.obj G)) := by
  let i := e₁.objObjPreimageIso (R'.obj (e₂.obj G))
  let r' : (L.op ⋙ yoneda.obj G).RepresentableBy (e₁.objPreimage (R'.obj (e₂.obj G))) :=
    { homEquiv {X} := (Functor.FullyFaithful.ofFullyFaithful e₁).homEquiv.trans
        ((i.homToEquiv).trans ((adj.homEquiv _ _).symm.trans
          (((α.app X).homFromEquiv).symm.trans h₂.homEquiv.symm)))
      homEquiv_comp {X X'} f g := by
        refine h₂.map_injective ?_
        have h := α.hom.naturality f
        simp only [Functor.comp_map] at h
        simp [Iso.homToEquiv, Iso.homFromEquiv, Functor.FullyFaithful.homEquiv,
          adj.homEquiv_naturality_left_symm, reassoc_of% h] }
  exact ⟨e₁.mapIso (r.uniqueUpToIso r') ≪≫ i⟩

end CategoryTheory
