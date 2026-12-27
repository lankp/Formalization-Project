/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.BaseChange
public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ChangeOfRings

/-!
# Base change of an extension of scalars along a pushout square

For a pushout square of commutative rings with sides `i : A → A'`, `g : A → R`, `j : A' → S`,
`l : R → S`, a homomorphism `e : B → A'` and `e' = j ∘ e`, the `R`-modules `R ⊗[A] (A' ⊗[B] X)` and
`S ⊗[B] X` are isomorphic, naturally in the `B`-module `X`.

## Main definitions

* `ModuleCat.extendScalarsCompBaseChangeIso`: the isomorphism.

## Main results

* `ModuleCat.hom_app_mk_mk_of_eq_extendScalarsCompBaseChangeIso`,
  `ModuleCat.hom_app_mk_smul_of_eq_extendScalarsCompBaseChangeIso`: its values on `1 ⊗ (1 ⊗ x)`, and
  its compatibility with the action of `A'`.

## Implementation notes

The two lemmas are stated for an isomorphism equal to `extendScalarsCompBaseChangeIso`, so that an
instance of the construction with a name of its own need not be unfolded in the statements:
unfolding is costly for the kernel when the rings are tensor products.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace ModuleCat

variable {A A' B R S : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing R] [CommRing S]
  {i : A →+* A'} {g : A →+* R} {j : A' →+* S} {l : R →+* S} {e : B →+* A'} {e' : B →+* S}

/-- For a pushout square of commutative rings with sides `i : A → A'`, `g : A → R`, `j : A' → S`,
`l : R → S`, a homomorphism `e : B → A'` and `e' = j ∘ e`, the isomorphism
`R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` of `R`-modules, natural in the `B`-module `X`. -/
def extendScalarsCompBaseChangeIso (he : j.comp e = e')
    (hsq : IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom g) (CommRingCat.ofHom j)
      (CommRingCat.ofHom l)) :
    (extendScalars.{u, u, u} e ⋙ restrictScalars.{u, u, u} i) ⋙ extendScalars.{u, u, u} g ≅
      extendScalars.{u, u, u} e' ⋙ restrictScalars.{u, u, u} l :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (extendScalarsBaseChangeIso i g j l hsq) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (extendScalarsComp' he) _

variable {he : j.comp e = e'}
  {hsq : IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom g) (CommRingCat.ofHom j)
    (CommRingCat.ofHom l)}

/-- The isomorphism `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` for a pushout square of rings sends `1 ⊗ y`, for
`y` in `A' ⊗[B] X`, to the image of `1 ⊗ y` under the isomorphism
`S ⊗[A'] (A' ⊗[B] X) ≅ S ⊗[B] X`. -/
lemma extendScalarsCompBaseChangeIso_hom_app_mk (X : ModuleCat.{u} B)
    (y : (extendScalars.{u, u, u} e).obj X) :
    (extendScalarsCompBaseChangeIso he hsq).hom.app X (ExtendScalars.mk
      (M := (restrictScalars.{u, u, u} i).obj ((extendScalars.{u, u, u} e).obj X)) g 1 y) =
        (extendScalarsComp' he).hom.app X (ExtendScalars.mk j 1 y) := by
  have h : (extendScalarsCompBaseChangeIso he hsq).hom.app X =
      (extendScalarsBaseChangeIso i g j l hsq).hom.app ((extendScalars.{u, u, u} e).obj X) ≫
        (restrictScalars.{u, u, u} l).map ((extendScalarsComp' he).hom.app X) := by
    simp [extendScalarsCompBaseChangeIso]
  exact (ConcreteCategory.congr_hom h _).trans
    (congrArg ((extendScalarsComp' he).hom.app X).hom
      (hom_app_mk_of_eq_extendScalarsBaseChangeIso rfl (map_one l) _ y))

variable
  {α : (extendScalars.{u, u, u} e ⋙ restrictScalars.{u, u, u} i) ⋙ extendScalars.{u, u, u} g ≅
    extendScalars.{u, u, u} e' ⋙ restrictScalars.{u, u, u} l}
  (hα : α = extendScalarsCompBaseChangeIso he hsq) (X : ModuleCat.{u} B)

include hα

/-- The isomorphism `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` sends `1 ⊗ (1 ⊗ x)` to `1 ⊗ x`.  The units of
`A'` and `S` are given up to equality. -/
lemma hom_app_mk_mk_of_eq_extendScalarsCompBaseChangeIso {w : A'} (hw : w = 1) {s : S} (hs : s = 1)
    (x : X) :
    α.hom.app X (ExtendScalars.mk (M := (restrictScalars.{u, u, u} i).obj
      ((extendScalars.{u, u, u} e).obj X)) g 1 (ExtendScalars.mk e w x)) =
        ExtendScalars.mk e' s x := by
  subst hα hw hs
  exact (extendScalarsCompBaseChangeIso_hom_app_mk (he := he) (hsq := hsq) X
    (ExtendScalars.mk e 1 x)).trans (extendScalarsComp'_hom_app_mk_one he X x)

/-- The isomorphism `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` is compatible with the action of `A'` on the
second factor. -/
lemma hom_app_mk_smul_of_eq_extendScalarsCompBaseChangeIso {t : A'} {s : S} (hs : j t = s)
    (y : (extendScalars.{u, u, u} e).obj X) :
    α.hom.app X (ExtendScalars.mk (M := (restrictScalars.{u, u, u} i).obj
        ((extendScalars.{u, u, u} e).obj X)) g 1 (t • y)) =
      s • (show (extendScalars.{u, u, u} e').obj X from
        α.hom.app X (ExtendScalars.mk (M := (restrictScalars.{u, u, u} i).obj
          ((extendScalars.{u, u, u} e).obj X)) g 1 y)) := by
  subst hα hs
  let c := (extendScalarsComp' he).hom.app X
  have h : ExtendScalars.mk j 1 (t • y) = j t • ExtendScalars.mk j 1 y := by
    rw [← ExtendScalars.mk_mul_map, ExtendScalars.smul_mk, mul_comm]
  have h₂ : c.hom (j t • ExtendScalars.mk j 1 y) = j t • c.hom (ExtendScalars.mk j 1 y) :=
    map_smul c.hom _ _
  have h₃ := extendScalarsCompBaseChangeIso_hom_app_mk (he := he) (hsq := hsq) X (t • y)
  have h₄ := extendScalarsCompBaseChangeIso_hom_app_mk (he := he) (hsq := hsq) X y
  exact h₃.trans ((congrArg c.hom h).trans (h₂.trans
    (congrArg (fun z : (extendScalars.{u, u, u} e').obj X ↦ j t • z) h₄.symm)))

end ModuleCat
