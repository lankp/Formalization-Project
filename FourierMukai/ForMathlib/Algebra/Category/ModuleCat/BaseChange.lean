/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.RingTheory.IsTensorProduct

/-!
# Base change of modules along a pushout square of rings

For a commutative square of commutative rings

```
R ⟶ A
↓   ↓
B ⟶ S
```

and an `A`-module `M` there is a natural morphism of `B`-modules `B ⊗[R] M ⟶ S ⊗[A] M`,
`b ⊗ m ↦ b ⊗ m`.  It is an isomorphism when the square is a pushout, by Mathlib's
`Algebra.IsPushout.cancelBaseChange`.

## Main definitions

* `ModuleCat.extendScalarsBaseChange`: the natural transformation from restriction to `R`
  followed by extension to `B`, to extension to `S` followed by restriction to `B`.
* `ModuleCat.extendScalarsBaseChangeIso`: the isomorphism for a pushout square of ring
  homomorphisms.

## Main results

* `ModuleCat.extendScalarsBaseChangeApp_mk`: its value on pure tensors.
* `ModuleCat.instIsIsoExtendScalarsBaseChange`: it is an isomorphism for a pushout square.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace ModuleCat

variable (R A B S : Type u) [CommRing R] [CommRing A] [CommRing B] [CommRing S]
  [Algebra R A] [Algebra R B] [Algebra R S] [Algebra A S] [Algebra B S]
  [IsScalarTower R A S] [IsScalarTower R B S]

/-- The morphism `B ⊗[R] M ⟶ S ⊗[A] M` of `B`-modules, `b ⊗ m ↦ b ⊗ m`, for an `A`-module `M`
and a commutative square of rings `R ⟶ A ⟶ S`, `R ⟶ B ⟶ S`. -/
def extendScalarsBaseChangeApp (M : ModuleCat.{u} A) :
    (extendScalars.{u, u, u} (algebraMap R B)).obj
        ((restrictScalars.{u, u, u} (algebraMap R A)).obj M) ⟶
      (restrictScalars.{u, u, u} (algebraMap B S)).obj
        ((extendScalars.{u, u, u} (algebraMap A S)).obj M) :=
  ((extendRestrictScalarsAdj.{u, u, u} (algebraMap R B)).homEquiv _ _).symm
    ((restrictScalars.{u, u, u} (algebraMap R A)).map
        ((extendRestrictScalarsAdj.{u, u, u} (algebraMap A S)).unit.app M) ≫
      (restrictScalarsComp'App (algebraMap R A) (algebraMap A S) (algebraMap R S)
        (IsScalarTower.algebraMap_eq R A S) _).inv ≫
      (restrictScalarsComp'App (algebraMap R B) (algebraMap B S) (algebraMap R S)
        (IsScalarTower.algebraMap_eq R B S) _).hom)

/-- The comparison morphism on pure tensors. -/
lemma extendScalarsBaseChangeApp_mk (M : ModuleCat.{u} A) (b : B)
    (m : (restrictScalars.{u, u, u} (algebraMap R A)).obj M) :
    extendScalarsBaseChangeApp R A B S M (ExtendScalars.mk (algebraMap R B) b m) =
      ExtendScalars.mk (algebraMap A S) (algebraMap B S b) (show M from m) := by
  rw [extendScalarsBaseChangeApp, ExtendScalars.homEquiv_symm_mk]
  exact (ExtendScalars.smul_mk (algebraMap A S) (algebraMap B S b) 1 (show M from m)).trans
    (by rw [mul_one])

/-- The base change morphisms `B ⊗[R] M ⟶ S ⊗[A] M`, natural in the `A`-module `M`. -/
def extendScalarsBaseChange :
    restrictScalars.{u, u, u} (algebraMap R A) ⋙ extendScalars.{u, u, u} (algebraMap R B) ⟶
      extendScalars.{u, u, u} (algebraMap A S) ⋙ restrictScalars.{u, u, u} (algebraMap B S) where
  app := extendScalarsBaseChangeApp R A B S
  naturality M N φ := by
    ext z
    induction z using ExtendScalars.induction_on with
    | mk b m =>
      simp only [Functor.comp_obj, Functor.comp_map, hom_comp, LinearMap.coe_comp,
        Function.comp_apply]
      rw [ExtendScalars.map_mk, extendScalarsBaseChangeApp_mk, extendScalarsBaseChangeApp_mk]
      exact (ExtendScalars.map_mk (algebraMap A S) φ _ _).symm
    | add x y hx hy => rw [map_add, map_add, hx, hy]

/-- For an `R₀`-algebra `S₀`, the module `(extendScalars (algebraMap R₀ S₀)).obj N` is the tensor
product `S₀ ⊗[R₀] N`, as additive groups. -/
def ExtendScalars.algebraMapEquiv {R₀ S₀ : Type u} [CommRing R₀] [CommRing S₀] [Algebra R₀ S₀]
    (N : ModuleCat.{u} R₀) :
    (extendScalars.{u, u, u} (algebraMap R₀ S₀)).obj N ≃+ S₀ ⊗[R₀] N :=
  (TensorProduct.congr
    (({ AddEquiv.refl S₀ with
        map_smul' := fun r (b : S₀) ↦ (Algebra.smul_def r b).symm }) :
      (restrictScalars.{u, u, u} (algebraMap R₀ S₀)).obj (ModuleCat.of S₀ S₀) ≃ₗ[R₀] S₀)
    (LinearEquiv.refl R₀ N)).toAddEquiv

/-- For an `R₀`-algebra `S₀` and an `R₀`-module `N`, the identification of the extension of scalars
of `N` to `S₀` with `S₀ ⊗[R₀] N` sends the pure tensor of `s` and `n` to `s ⊗ n`. -/
lemma ExtendScalars.algebraMapEquiv_mk {R₀ S₀ : Type u} [CommRing R₀] [CommRing S₀]
    [Algebra R₀ S₀] (N : ModuleCat.{u} R₀) (s : S₀) (n : N) :
    ExtendScalars.algebraMapEquiv N (ExtendScalars.mk (algebraMap R₀ S₀) s n) = s ⊗ₜ[R₀] n :=
  rfl

variable [Algebra.IsPushout R B A S]

/-- For a pushout square of rings, the base change morphism `B ⊗[R] M ⟶ S ⊗[A] M` is bijective. -/
theorem extendScalarsBaseChangeApp_bijective (M : ModuleCat.{u} A) :
    Function.Bijective (extendScalarsBaseChangeApp R A B S M) := by
  let : Module R M := Module.compHom M (algebraMap R A)
  have : IsScalarTower R A M := ⟨fun r a m ↦ by
    rw [Algebra.smul_def]
    exact mul_smul _ _ _⟩
  let e₁ : (extendScalars.{u, u, u} (algebraMap R B)).obj
      ((restrictScalars.{u, u, u} (algebraMap R A)).obj M) ≃+ B ⊗[R] M :=
    ExtendScalars.algebraMapEquiv (S₀ := B) ((restrictScalars.{u, u, u} (algebraMap R A)).obj M)
  let e₂ := ExtendScalars.algebraMapEquiv (S₀ := S) M
  let c := (Algebra.IsPushout.cancelBaseChange R B A S M).symm
  have key : ∀ x, e₂ (extendScalarsBaseChangeApp R A B S M x) = c (e₁ x) := fun x ↦ by
    induction x using ExtendScalars.induction_on with
    | mk b m =>
      rw [extendScalarsBaseChangeApp_mk, ExtendScalars.algebraMapEquiv_mk]
      exact (Algebra.IsPushout.cancelBaseChange_symm_tmul R B A S M b m).symm
    | add x y hx hy =>
      exact (map_add (e₂.toAddMonoidHom.comp
        (extendScalarsBaseChangeApp R A B S M).hom.toAddMonoidHom) x y).trans
          ((congrArg₂ (· + ·) hx hy).trans
            (map_add (c.toAddMonoidHom.comp e₁.toAddMonoidHom) x y).symm)
  have h : (extendScalarsBaseChangeApp R A B S M : _ → _) = e₂.symm ∘ c ∘ e₁ :=
    funext fun x ↦ e₂.injective ((key x).trans (e₂.apply_symm_apply _).symm)
  rw [h]
  exact e₂.symm.bijective.comp (c.bijective.comp e₁.bijective)

/-- For a pushout square of rings, the base change transformation is an isomorphism. -/
instance instIsIsoExtendScalarsBaseChange : IsIso (extendScalarsBaseChange R A B S) :=
  have : ∀ M, IsIso ((extendScalarsBaseChange R A B S).app M) := fun M ↦
    (ConcreteCategory.isIso_iff_bijective _).2 (extendScalarsBaseChangeApp_bijective R A B S M)
  NatIso.isIso_of_isIso_app _

section RingHom

variable {R A B S : Type u} [CommRing R] [CommRing A] [CommRing B] [CommRing S]
  (f : R →+* A) (g : R →+* B) (h : A →+* S) (i : B →+* S)

/-- For a pushout square of commutative rings with sides `f : R →+* A`, `g : R →+* B`,
`h : A →+* S`, `i : B →+* S`, the isomorphism `B ⊗[R] M ≅ S ⊗[A] M` of `B`-modules, natural in
the `A`-module `M`.  AxiomMath has the comparison morphism as
`RingTheory.TorIndependence.canonicalUnderivedBaseChangeComparison`, which the modules on Mathlib
alone cannot import. -/
def extendScalarsBaseChangeIso
    (hsq : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom h)
      (CommRingCat.ofHom i)) :
    restrictScalars.{u, u, u} f ⋙ extendScalars.{u, u, u} g ≅
      extendScalars.{u, u, u} h ⋙ restrictScalars.{u, u, u} i :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := h.toAlgebra
  letI := i.toAlgebra
  letI := (h.comp f).toAlgebra
  haveI : IsScalarTower R A S := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower R B S := .of_algebraMap_eq fun r ↦
    congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of S ↦ φ.hom r) hsq.w
  haveI : Algebra.IsPushout R B A S := CommRingCat.isPushout_iff_isPushout.1 hsq.flip
  asIso (extendScalarsBaseChange R A B S)

/-- The base change isomorphism on pure tensors: `b ⊗ m ↦ i b ⊗ m`. -/
lemma extendScalarsBaseChangeIso_hom_app_mk
    (hsq : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom h)
      (CommRingCat.ofHom i)) (M : ModuleCat.{u} A) (b : B)
    (m : (restrictScalars.{u, u, u} f).obj M) :
    (extendScalarsBaseChangeIso f g h i hsq).hom.app M (ExtendScalars.mk g b m) =
      ExtendScalars.mk h (i b) (show M from m) :=
  letI := f.toAlgebra
  letI := g.toAlgebra
  letI := h.toAlgebra
  letI := i.toAlgebra
  letI := (h.comp f).toAlgebra
  haveI : IsScalarTower R A S := .of_algebraMap_eq fun _ ↦ rfl
  haveI : IsScalarTower R B S := .of_algebraMap_eq fun r ↦
    congrArg (fun φ : CommRingCat.of R ⟶ CommRingCat.of S ↦ φ.hom r) hsq.w
  extendScalarsBaseChangeApp_mk R A B S M b m

section Equation

variable {f g h i}
  {hsq : IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom g) (CommRingCat.ofHom h)
      (CommRingCat.ofHom i)}
  {α : restrictScalars.{u, u, u} f ⋙ extendScalars.{u, u, u} g ≅
    extendScalars.{u, u, u} h ⋙ restrictScalars.{u, u, u} i}
  (hα : α = extendScalarsBaseChangeIso f g h i hsq) {b : B} {s : S} (hs : i b = s)
  (M : ModuleCat.{u} A) (m : M)

include hα hs

/-- The base change isomorphism on pure tensors, for an isomorphism `α` equal to it and an element
`s` equal to `i b`: so an instance of the construction with a name of its own need not be unfolded
in the statement. -/
lemma hom_app_mk_of_eq_extendScalarsBaseChangeIso :
    α.hom.app M (ExtendScalars.mk (M := (restrictScalars.{u, u, u} f).obj M) g b m) =
      ExtendScalars.mk h s m := by
  subst hα hs
  exact extendScalarsBaseChangeIso_hom_app_mk f g h i hsq M b m

/-- The inverse of the base change isomorphism on pure tensors. -/
lemma inv_app_mk_of_eq_extendScalarsBaseChangeIso :
    α.inv.app M (ExtendScalars.mk h s m) =
      ExtendScalars.mk (M := (restrictScalars.{u, u, u} f).obj M) g b m :=
  (congrArg (α.inv.app M).hom (hom_app_mk_of_eq_extendScalarsBaseChangeIso hα hs M m).symm).trans
    (ConcreteCategory.congr_hom (α.hom_inv_id_app M) _)

end Equation

end RingHom

end ModuleCat
