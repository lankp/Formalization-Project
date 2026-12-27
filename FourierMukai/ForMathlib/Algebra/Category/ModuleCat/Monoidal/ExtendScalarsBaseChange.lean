/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.BaseChange
public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.Monoidal.ExtendScalars

/-!
# Tensoring an extension of scalars along a pushout square

Let `A → A'`, `A → R`, `A' → S`, `R → S` be a pushout square of commutative rings and `B → A'` a
homomorphism.  For a `B`-module `X`, the `A`-modules `R ⊗[A] (A' ⊗[B] X)` and `S ⊗[B] X` are
isomorphic.  This file constructs the isomorphism, natural in `X`, and shows that it is compatible
with the multiplications by the elements of `R` and of `A'`.

## Main definitions

* `ModuleCat.mulLeftHom`: multiplication by an element of an `A`-algebra `R` as an endomorphism of
  the `A`-module `R`.
* `ModuleCat.extendScalarsTensorLeftIso`: the isomorphism `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X`.

## Main results

* `ModuleCat.extendScalarsTensorLeftIso_hom_app_tmul`: its value `r ⊗ (w ⊗ x) ↦ (r w) ⊗ x`.
* `ModuleCat.tensoringLeft_map_mulLeftHom_comp_of_eq_extendScalarsTensorLeftIso`,
  `ModuleCat.tensoringLeft_obj_map_smul_comp_of_eq_extendScalarsTensorLeftIso`: the compatibility
  with multiplications.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace ModuleCat

/-- Multiplication by an element `r` of an `A`-algebra `R`, as an endomorphism of the `A`-module
`R`. -/
def mulLeftHom (A : Type u) {R : Type u} [CommRing A] [CommRing R] [Algebra A R] (r : R) :
    ModuleCat.of A R ⟶ ModuleCat.of A R :=
  ModuleCat.ofHom (LinearMap.mulLeft A r)

/-- The endomorphism `mulLeftHom A r` of the `A`-module `R` sends `x` to `r * x`. -/
@[simp]
lemma mulLeftHom_apply (A : Type u) {R : Type u} [CommRing A] [CommRing R] [Algebra A R]
    (r x : R) : mulLeftHom A r x = r * x :=
  rfl

/-- The isomorphism between the extension of scalars along a composite and the composite of the
extensions sends `s ⊗ (t ⊗ m)` to `(s t) ⊗ m`. -/
lemma extendScalarsComp_inv_app_mk_mk {R₁ R₂ R₃ : Type u} [CommRing R₁] [CommRing R₂]
    [CommRing R₃] (f₁₂ : R₁ →+* R₂) (f₂₃ : R₂ →+* R₃) (M : ModuleCat.{u} R₁) (s : R₃) (t : R₂)
    (m : M) :
    (extendScalarsComp f₁₂ f₂₃).inv.app M (ExtendScalars.mk f₂₃ s (ExtendScalars.mk f₁₂ t m)) =
      ExtendScalars.mk (f₂₃.comp f₁₂) (s * f₂₃ t) m := by
  have h₁ : ExtendScalars.mk f₁₂ t m = t • ExtendScalars.mk f₁₂ 1 m := by
    rw [ExtendScalars.smul_mk, mul_one]
  have h₂ : ExtendScalars.mk f₂₃ s (ExtendScalars.mk f₁₂ t m) =
      (s * f₂₃ t) • ExtendScalars.mk f₂₃ 1 (ExtendScalars.mk f₁₂ 1 m) := by
    rw [ExtendScalars.smul_mk, mul_one, h₁, ExtendScalars.mk_mul_map]
  rw [h₂]
  exact (map_smul ((extendScalarsComp f₁₂ f₂₃).inv.app M).hom _ _).trans
    ((congrArg ((s * f₂₃ t) • ·) (extendScalarsComp_inv_app_mk_one f₁₂ f₂₃ M m)).trans
      ((ExtendScalars.smul_mk _ _ _ _).trans (by rw [mul_one])))

variable {A A' B R S : Type u} [CommRing A] [CommRing A'] [CommRing B] [CommRing R] [CommRing S]
  [Algebra A R] [Algebra A S] (i : A →+* A') (j : A' →+* S) (l : R →+* S) (e : B →+* A')
  {e' : B →+* S} (he : j.comp e = e')
  (hsq : IsPushout (CommRingCat.ofHom i) (CommRingCat.ofHom (algebraMap A R))
    (CommRingCat.ofHom j) (CommRingCat.ofHom l))
  (hl : algebraMap A S = l.comp (algebraMap A R))

/-- For a pushout square `A → A'`, `A → R`, `A' → S`, `R → S` of commutative rings and a
homomorphism `B → A'`, the isomorphism `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` of `A`-modules, natural in
the `B`-module `X`: base change along the square (`ModuleCat.extendScalarsBaseChangeIso`). -/
def extendScalarsTensorLeftIso :
    extendScalars.{u, u, u} e ⋙ restrictScalars.{u, u, u} i ⋙ tensorLeft (ModuleCat.of A R) ≅
      extendScalars.{u, u, u} e' ⋙ restrictScalars.{u, u, u} (algebraMap A S) :=
  Functor.isoWhiskerLeft (extendScalars.{u, u, u} e)
      (Functor.isoWhiskerLeft _ (tensorLeftIsoExtendRestrictScalars A R).symm ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (extendScalarsBaseChangeIso i (algebraMap A R) j l hsq)
          (restrictScalars.{u, u, u} (algebraMap A R)) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ (restrictScalarsComp'.{u} (algebraMap A R) l
          (algebraMap A S) hl).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (extendScalarsComp' he) (restrictScalars.{u, u, u} (algebraMap A S))

/-- The isomorphism `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` sends `r ⊗ (w ⊗ x)` to `(r w) ⊗ x`. -/
lemma extendScalarsTensorLeftIso_hom_app_tmul (X : ModuleCat.{u} B) (r : R) (w : A') (x : X) :
    (extendScalarsTensorLeftIso i j l e he hsq hl).hom.app X
      (r ⊗ₜ[A] (ExtendScalars.mk e w x :
        (restrictScalars.{u, u, u} i).obj ((extendScalars.{u, u, u} e).obj X))) =
      ExtendScalars.mk e' (l r * j w) x := by
  subst he
  have ha := tensorLeftIsoExtendRestrictScalars_inv_app_tmul A R
    ((restrictScalars.{u, u, u} i).obj ((extendScalars.{u, u, u} e).obj X)) r
    (ExtendScalars.mk e w x)
  have hb := extendScalarsBaseChangeIso_hom_app_mk i (algebraMap A R) j l hsq
    ((extendScalars.{u, u, u} e).obj X) r (ExtendScalars.mk e w x)
  have hc := extendScalarsComp_inv_app_mk_mk e j X (l r) w x
  simp only [extendScalarsTensorLeftIso, extendScalarsComp', Iso.trans_hom,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom, Iso.symm_hom, NatTrans.comp_app,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Functor.associator_inv_app,
    Category.id_comp, ModuleCat.hom_comp, LinearMap.comp_apply, eqToIso_refl, Iso.refl_hom,
    Category.comp_id]
  rw [ha]
  exact (congrArg _ hb).trans hc

/-- Two morphisms of `A`-modules out of `R ⊗[A] (A' ⊗[B] X)` which agree on the elements
`r ⊗ (w ⊗ x)` are equal. -/
lemma tensor_restrict_extendScalars_hom_ext {X : ModuleCat.{u} B} {Z : ModuleCat.{u} A}
    {f g : ModuleCat.of A R ⊗ (restrictScalars.{u, u, u} i).obj
      ((extendScalars.{u, u, u} e).obj X) ⟶ Z}
    (h : ∀ (r : R) (w : A') (x : X),
      f (r ⊗ₜ[A] (ExtendScalars.mk e w x :
        (restrictScalars.{u, u, u} i).obj ((extendScalars.{u, u, u} e).obj X))) =
      g (r ⊗ₜ[A] (ExtendScalars.mk e w x :
        (restrictScalars.{u, u, u} i).obj ((extendScalars.{u, u, u} e).obj X)))) : f = g := by
  refine ModuleCat.hom_ext (TensorProduct.ext' fun r y ↦ ?_)
  let φ := f.hom.comp (TensorProduct.mk A R _ r)
  let ψ := g.hom.comp (TensorProduct.mk A R _ r)
  exact ExtendScalars.induction_on (motive := fun y ↦ φ y = ψ y) _ y (h r) fun y y' hy hy' ↦
    (map_add φ y y').trans ((congrArg₂ (· + ·) hy hy').trans (map_add ψ y y').symm)

section Equation

/-! The following lemmas are stated for an isomorphism `α` equal to `extendScalarsTensorLeftIso`, so
that an instance of the construction with a name of its own need not be unfolded in the statements:
unfolding is costly for the kernel when the rings are tensor products. -/

variable (α : extendScalars.{u, u, u} e ⋙ restrictScalars.{u, u, u} i ⋙
      tensorLeft (ModuleCat.of A R) ≅
    extendScalars.{u, u, u} e' ⋙ restrictScalars.{u, u, u} (algebraMap A S))
  (hα : α = extendScalarsTensorLeftIso i j l e he hsq hl)

include hα

/-- The isomorphism `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` sends `1 ⊗ (1 ⊗ x)` to `1 ⊗ x`.  The units of
`A'` and `S` are given up to equality, as `α` is. -/
lemma hom_app_one_tmul_of_eq_extendScalarsTensorLeftIso {w : A'} (hw : w = 1) {s : S} (hs : s = 1)
    (X : ModuleCat.{u} B) (x : X) :
    α.hom.app X ((1 : R) ⊗ₜ[A] (ExtendScalars.mk e w x :
        (restrictScalars.{u, u, u} i).obj ((extendScalars.{u, u, u} e).obj X))) =
      ExtendScalars.mk e' s x := by
  subst hα hw hs
  rw [extendScalarsTensorLeftIso_hom_app_tmul, map_one, map_one, mul_one]

/-- Multiplication by `r : R` on the first factor of `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` is
multiplication by the image of `r` in `S`. -/
lemma tensoringLeft_map_mulLeftHom_comp_of_eq_extendScalarsTensorLeftIso (r : R) {s : S}
    (hs : l r = s) (X : ModuleCat.{u} B) :
    ((tensoringLeft (ModuleCat.{u} A)).map (mulLeftHom A r)).app
        ((restrictScalars.{u, u, u} i).obj ((extendScalars.{u, u, u} e).obj X)) ≫ α.hom.app X =
    α.hom.app X ≫ (restrictScalars.{u, u, u} (algebraMap A S)).map
      (s • 𝟙 ((extendScalars.{u, u, u} e').obj X)) := by
  subst hα hs
  refine tensor_restrict_extendScalars_hom_ext i e fun s w x ↦ ?_
  have h := extendScalarsTensorLeftIso_hom_app_tmul i j l e he hsq hl X s w x
  refine (extendScalarsTensorLeftIso_hom_app_tmul i j l e he hsq hl X (r * s) w x).trans
    (Eq.trans ?_ (congrArg (fun v : (extendScalars.{u, u, u} e').obj X ↦ l r • v) h).symm)
  rw [ExtendScalars.smul_mk, map_mul, mul_assoc]

/-- Multiplication by `t : A'` on the second factor of `R ⊗[A] (A' ⊗[B] X) ≅ S ⊗[B] X` is
multiplication by the image of `t` in `S`. -/
lemma tensoringLeft_obj_map_smul_comp_of_eq_extendScalarsTensorLeftIso (t : A') {s : S}
    (hs : j t = s) (X : ModuleCat.{u} B) :
    ((tensoringLeft (ModuleCat.{u} A)).obj (ModuleCat.of A R)).map
        ((restrictScalars.{u, u, u} i).map (t • 𝟙 ((extendScalars.{u, u, u} e).obj X))) ≫
      α.hom.app X =
    α.hom.app X ≫ (restrictScalars.{u, u, u} (algebraMap A S)).map
      (s • 𝟙 ((extendScalars.{u, u, u} e').obj X)) := by
  subst hα hs
  refine tensor_restrict_extendScalars_hom_ext i e fun s w x ↦ ?_
  have h := extendScalarsTensorLeftIso_hom_app_tmul i j l e he hsq hl X s w x
  refine (congrArg (fun v : (extendScalars.{u, u, u} e).obj X ↦
    (extendScalarsTensorLeftIso i j l e he hsq hl).hom.app X (s ⊗ₜ[A] v))
      (ExtendScalars.smul_mk e t w x)).trans
    ((extendScalarsTensorLeftIso_hom_app_tmul i j l e he hsq hl X s _ x).trans (Eq.trans ?_
      (congrArg (fun v : (extendScalars.{u, u, u} e').obj X ↦ j t • v) h).symm))
  rw [ExtendScalars.smul_mk, map_mul, mul_left_comm]

end Equation

end ModuleCat
