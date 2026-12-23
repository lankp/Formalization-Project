/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.BaseChange

/-!
# Extension of scalars of a ring in a pushout square

For a pushout square of commutative rings with sides `f : R → A`, `g : R → B`, `h : A → S` and
`i : B → S`, the extension of scalars along `g` of the `R`-module `A` is the `B`-module `S`.

## Main definitions

* `ModuleCat.extendScalarsPushoutIso`: the isomorphism `B ⊗[R] A ≅ S`, `b ⊗ a ↦ i b * h a`.

## Tags

extension of scalars, pushout
-/

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace ModuleCat

variable {R A B S : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
  (f : R →+* A) (g : R →+* B) (h : A →+* S) (i : B →+* S)
  (hsq : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom h)
    (CommRingCat.ofHom i))

/-- For a commutative square of commutative rings, the homomorphism `h : A → S` as a morphism of
`R`-modules. -/
def ofSquare (hw : h.comp f = i.comp g) :
    (restrictScalars.{u, u, u} f).obj (ModuleCat.of A A) ⟶
      (restrictScalars.{u, u, u} g).obj ((restrictScalars.{u, u, u} i).obj (ModuleCat.of S S)) :=
  ModuleCat.ofHom (X := (restrictScalars.{u, u, u} f).obj (ModuleCat.of A A))
    (Y := (restrictScalars.{u, u, u} g).obj ((restrictScalars.{u, u, u} i).obj
      (ModuleCat.of S S)))
    { toFun a := h a
      map_add' := map_add h
      map_smul' r a := (map_mul h (f r) a).trans (congrArg (· * h a) (RingHom.congr_fun hw r)) }

/-- For a commutative square of commutative rings, the morphism `B ⊗[R] A ⟶ S` of `B`-modules,
`b ⊗ a ↦ i b * h a`. -/
def extendScalarsSquareHom (hw : h.comp f = i.comp g) :
    (extendScalars.{u, u, u} g).obj ((restrictScalars.{u, u, u} f).obj (ModuleCat.of A A)) ⟶
      (restrictScalars.{u, u, u} i).obj (ModuleCat.of S S) :=
  ((extendRestrictScalarsAdj.{u, u, u} g).homEquiv _ _).symm (ofSquare f g h i hw)

lemma extendScalarsSquareHom_mk (hw : h.comp f = i.comp g) (b : B) (a : A) :
    extendScalarsSquareHom f g h i hw
      (ExtendScalars.mk (M := (restrictScalars.{u, u, u} f).obj (ModuleCat.of A A)) g b a) =
        (i b * h a : S) :=
  ExtendScalars.homEquiv_symm_mk g (ofSquare f g h i hw) b a

include hsq in
/-- For a pushout square of commutative rings, the morphism `B ⊗[R] A ⟶ S` is bijective. -/
theorem extendScalarsSquareHom_bijective (hw : h.comp f = i.comp g) :
    Function.Bijective (extendScalarsSquareHom f g h i hw) := by
  let := f.toAlgebra
  let := g.toAlgebra
  let := h.toAlgebra
  let := i.toAlgebra
  let := (h.comp f).toAlgebra
  have : IsScalarTower R A S := .of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower R B S := .of_algebraMap_eq fun r ↦ RingHom.congr_fun hw r
  have hp : Algebra.IsPushout R B A S := CommRingCat.isPushout_iff_isPushout.1 hsq.flip
  let e₁ : (extendScalars.{u, u, u} (algebraMap R B)).obj
      ((restrictScalars.{u, u, u} (algebraMap R A)).obj (ModuleCat.of A A)) ≃+
        B ⊗[R] ((restrictScalars.{u, u, u} (algebraMap R A)).obj (ModuleCat.of A A)) :=
    ExtendScalars.algebraMapEquiv (S₀ := B) _
  let l : ((restrictScalars.{u, u, u} (algebraMap R A)).obj (ModuleCat.of A A)) ≃ₗ[R] A :=
    { AddEquiv.refl A with map_smul' := fun r (a : A) ↦ (Algebra.smul_def r a).symm }
  let e : (extendScalars.{u, u, u} g).obj
      ((restrictScalars.{u, u, u} f).obj (ModuleCat.of A A)) ≃+ S :=
    (e₁.trans (TensorProduct.congr (.refl R B) l).toAddEquiv).trans hp.out.equiv.toAddEquiv
  have key : ∀ x, extendScalarsSquareHom f g h i hw x = e x := fun x ↦ by
    induction x using ExtendScalars.induction_on with
    | mk b a =>
      exact (extendScalarsSquareHom_mk f g h i hw b a).trans
        ((Algebra.smul_def b (h a)).symm.trans (hp.out.equiv_tmul b _).symm)
    | add x y hx hy =>
      exact (map_add (extendScalarsSquareHom f g h i hw).hom x y).trans
        ((congrArg₂ (· + ·) hx hy).trans (map_add e x y).symm)
  exact (funext key : (extendScalarsSquareHom f g h i hw : _ → _) = e) ▸ e.bijective

/-- For a pushout square of commutative rings with sides `f : R → A`, `g : R → B`, `h : A → S` and
`i : B → S`, the isomorphism `B ⊗[R] A ≅ S` of `B`-modules, `b ⊗ a ↦ i b * h a`. -/
def extendScalarsPushoutIso :
    (extendScalars.{u, u, u} g).obj ((restrictScalars.{u, u, u} f).obj (ModuleCat.of A A)) ≅
      (restrictScalars.{u, u, u} i).obj (ModuleCat.of S S) :=
  have hw : h.comp f = i.comp g := congrArg CommRingCat.Hom.hom hsq.w
  @asIso _ _ _ _ (extendScalarsSquareHom f g h i hw)
    ((ConcreteCategory.isIso_iff_bijective _).2
      (extendScalarsSquareHom_bijective f g h i hsq hw))

lemma extendScalarsPushoutIso_hom_mk (b : B) (a : A) :
    (extendScalarsPushoutIso f g h i hsq).hom
      (ExtendScalars.mk (M := (restrictScalars.{u, u, u} f).obj (ModuleCat.of A A)) g b a) =
        (i b * h a : S) :=
  extendScalarsSquareHom_mk f g h i _ b a

end ModuleCat
