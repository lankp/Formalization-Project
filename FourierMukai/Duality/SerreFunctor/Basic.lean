/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Duality.SerreFunctor.Defs

/-!
# Characterizing lemmas for the bifunctors of relative Serre functors

Lemmas on the definitions of `FourierMukai/Duality/SerreFunctor/Defs.lean`: the values of `Rf_*
R𝓗om(P, Q)` and `R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)` on objects and morphisms.  Other files use them, and
not the bodies of the definitions.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite

namespace FourierMukai.Duality

open FourierMukai.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X Y : AlgebraicSpaces B S hS}

/-- The value of the bifunctor `Rf_* R𝓗om(-, -)` at `(P, Q)` is `Rf_* R𝓗om(P, Q)`. -/
@[simp] theorem pushSheafHom_obj_obj (f : Y ⟶ X) (P : (D B S hS Y)ᵒᵖ) (Q : D B S hS Y) :
    ((pushSheafHom f).obj P).obj Q = (push f).obj (sheafHomObj P.unop Q) := rfl

/-- In the second variable, the bifunctor `Rf_* R𝓗om(P, -)` sends `q : Q ⟶ Q'` to `Rf_*` of the
morphism `R𝓗om(P, Q) ⟶ R𝓗om(P, Q')` induced by `q`. -/
@[simp] theorem pushSheafHom_obj_map (f : Y ⟶ X) (P : (D B S hS Y)ᵒᵖ)
    {Q Q' : D B S hS Y} (q : Q ⟶ Q') :
    ((pushSheafHom f).obj P).map q = (push f).map (((AlgebraicSpace.sheafHom Y).obj P).map q) := rfl

/-- In the first variable, the bifunctor `Rf_* R𝓗om(-, Q)` sends a morphism `p` of the opposite
category to `Rf_*` of the morphism which `p` induces on `R𝓗om(-, Q)`. -/
@[simp] theorem pushSheafHom_map_app (f : Y ⟶ X) {P P' : (D B S hS Y)ᵒᵖ} (p : P ⟶ P')
    (Q : D B S hS Y) :
    ((pushSheafHom f).map p).app Q = (push f).map (((AlgebraicSpace.sheafHom Y).map p).app Q) := rfl

/-- The value of the bifunctor `R𝓗om(Rf_* R𝓗om(-, -), 𝒪_X)` at `(Q, P)` is
`R𝓗om(Rf_* R𝓗om(P, Q), 𝒪_X)`. -/
@[simp] theorem dualPushSheafHom_obj_obj (f : Y ⟶ X) (Q : (D B S hS Y)ᵒᵖ) (P : D B S hS Y) :
    ((dualPushSheafHom f).obj Q).obj P =
      sheafHomObj ((push f).obj (sheafHomObj P Q.unop)) (IntegralTransform.structureObj X) := rfl

/-- A morphism `p : P ⟶ P'` induces `R𝓗om(P', Q) ⟶ R𝓗om(P, Q)`; the bifunctor
`R𝓗om(Rf_* R𝓗om(-, Q), 𝒪_X)` sends `p` to the morphism obtained from this one by `Rf_*` and
`R𝓗om(-, 𝒪_X)`. -/
@[simp] theorem dualPushSheafHom_obj_map (f : Y ⟶ X) (Q : (D B S hS Y)ᵒᵖ)
    {P P' : D B S hS Y} (p : P ⟶ P') :
    ((dualPushSheafHom f).obj Q).map p =
      ((AlgebraicSpace.sheafHom X).map
        ((push f).map (((AlgebraicSpace.sheafHom Y).map p.op).app Q.unop)).op).app
        (IntegralTransform.structureObj X) := rfl

/-- A morphism `q` from `Q` to `Q'` in the opposite category induces `R𝓗om(P, Q') ⟶ R𝓗om(P, Q)`; the
bifunctor `R𝓗om(Rf_* R𝓗om(P, -), 𝒪_X)` sends `q` to the morphism obtained from this one by `Rf_*`
and `R𝓗om(-, 𝒪_X)`. -/
@[simp] theorem dualPushSheafHom_map_app (f : Y ⟶ X) {Q Q' : (D B S hS Y)ᵒᵖ} (q : Q ⟶ Q')
    (P : D B S hS Y) :
    ((dualPushSheafHom f).map q).app P =
      ((AlgebraicSpace.sheafHom X).map
        ((push f).map (((AlgebraicSpace.sheafHom Y).obj (op P)).map q.unop)).op).app
        (IntegralTransform.structureObj X) := rfl

end FourierMukai.Duality
