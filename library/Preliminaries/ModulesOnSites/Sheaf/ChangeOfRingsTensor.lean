/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ChangeOfRingsTensor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Monoidal
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Preliminaries.Tags.StacksAttribute

/-! # Change of rings for presheaves of modules is monoidal

Let `θ : O₁ ⟶ O₂` be a morphism of presheaves of commutative rings on a category `C`. The
change-of-rings functor `DCAG.PresheafOfModules.ChangeOfRings.changeOfRings θ`, i.e.
`G ↦ O₂ ⊗_{p,O₁} G`, carries the objectwise tensor product to the objectwise tensor product:

`O₂ ⊗_{O₁} (A ⊗_{O₁} B) ≅ (O₂ ⊗_{O₁} A) ⊗_{O₂} (O₂ ⊗_{O₁} B)`,

naturally in `A` and `B`. Objectwise this is Mathlib's
`TensorProduct.AlgebraTensorModule.distribBaseChange`, which is the comparison isomorphism of
Mathlib's `(ModuleCat.extendScalars _).Monoidal` instance; the content of this file is that it
is compatible with the restriction maps of the presheaves, and natural in both arguments.

This is the presheaf-level half of step 4 of the chain of bijections recorded in
`Preliminaries.ModulesOnSites.Sheaf.InverseImageTensor`, whose assembly is Tag 03EL
(`f^*(F ⊗_{O_D} G) ≅ f^*F ⊗_{O_C} f^*G` for a morphism of ringed topoi): the pullback of
Stacks 03D6 part (2) is by definition the inverse image followed by extension of scalars, so
base change of a tensor product is exactly what step 4 asks for.

## Main definitions

* `DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsTensorAppIso`: the objectwise comparison
  isomorphism, namely `TensorProduct.AlgebraTensorModule.distribBaseChange` on sections over a
  fixed object.
* `DCAG.PresheafOfModules.ChangeOfRings.changeOfRingsTensorObjIso`: the comparison as an
  isomorphism of presheaves of `O₂`-modules.

## Main results

* `DCAG.PresheafOfModules.ChangeOfRings.linearMap_ext_tmul_tmul`: two `S`-linear maps out of
  `S ⊗[R] (M ⊗[R] N)` agree as soon as they agree on the elements `a ⊗ₜ (m ⊗ₜ n)`.

## Implementation notes

Both the naturality square in the site variable and the naturality square in the two module
variables are checked on the elements `a ⊗ₜ (x ⊗ₜ y)`, using
`DCAG.PresheafOfModules.ChangeOfRings.linearMap_ext_tmul_tmul`. The second is then `rfl`; the
first needs exactly one fact, that the restriction map of `O₂` preserves `1`, because
`distribBaseChange` puts a `1` in the last slot.

Reaching that fact needs care, and none of `rw`, `simp` or a type ascription on a binder gets
there. A section of `A` carried along a restriction map has type
`((ModuleCat.restrictScalars _).obj (A.obj Y))`, which is the carrier of `A.obj Y` with the
scalars of the *source* object, so a tensor formed against it over `O₁.obj Y` has no `Module`
instance below default transparency. The two moves that do work, and which are used below, are
to coerce each such *term* with `show A.obj Y from _` — a `show … from` ascription on a term
checks at default transparency, unlike an ascription on a binder — and to spell every base ring
of a `⊗ₜ` as `DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf O₁` or
`DCAG.PresheafOfModules.ChangeOfRings.ringPresheaf O₂` rather than
`O₁.obj _` or `O₂.obj _`, so that a single spelling of the algebra instance serves the whole
term. With both in place the goal can be restated as the equation it really is, and closes with
one `rw`.

**The monoidal structure.** The comparison isomorphism and its two naturality squares are
exactly the data of a `CategoryTheory.Functor.CoreMonoidal` structure on change of rings, once
the comparison of the tensor units is added. The three coherences are checked objectwise, and
there the functor is Mathlib's `ModuleCat.extendScalars`, whose own monoidal structure has
`TensorProduct.AlgebraTensorModule.distribBaseChange` as its cotensorator and
`TensorProduct.AlgebraTensorModule.rid` as its unit comparison; so the coherences hold on the
elements `1 ⊗ₜ …` for the same reasons they do there. Checking on `1 ⊗ₜ …` rather than on
`a ⊗ₜ …` is what makes the two naturality squares and associativity definitional: with a general
scalar `a` in front, associativity is still an identity but no longer a definitional one. The
reduction is `DCAG.PresheafOfModules.ChangeOfRings.linearMap_ext_one_tmul`, which is the
`ModuleCat.ExtendScalars.hom_ext` of Mathlib read as a statement about linear maps.

The module universe is the universe of the ring sections. This is forced: Mathlib's monoidal
structure on presheaves of modules is only available for `PresheafOfModules.{w}` over a ring
presheaf of the shape `O ⋙ forget₂ CommRingCat RingCat` with `O : Cᵒᵖ ⥤ CommRingCat.{w}`.

## References

* [Stacks Project, Tag 03CU](https://stacks.math.columbia.edu/tag/03CU)
* [Stacks Project, Tag 03EL](https://stacks.math.columbia.edu/tag/03EL)
-/

@[expose] public noncomputable section

open CategoryTheory MonoidalCategory TensorProduct

universe w v u

namespace DCAG.PresheafOfModules.ChangeOfRings

/-- The sections of `ringPresheaf O` form a commutative ring (instance search no longer unfolds
the composite `O ⋙ forget₂ CommRingCat RingCat` to find it). -/
local instance commRingRingPresheafObj {C : Type u} [Category.{v} C]
    (O : Cᵒᵖ ⥤ CommRingCat.{w}) (X : Cᵒᵖ) : CommRing ((ringPresheaf O).obj X) :=
  inferInstanceAs (CommRing (O.obj X))

/-! ## Extensionality for linear maps out of a base-changed tensor product -/

section Ext

/-- Two `S`-linear maps out of `S ⊗[R] M` agree as soon as they agree on the elements
`a ⊗ₜ m`. -/
private theorem linearMap_ext_tmul_aux {R S : Type w} [CommRing R] [CommRing S] [Algebra R S]
    {M P : Type w} [AddCommGroup M] [Module R M] [AddCommGroup P] [Module S P]
    {α β : (S ⊗[R] M) →ₗ[S] P} (h : ∀ (a : S) (m : M), α (a ⊗ₜ m) = β (a ⊗ₜ m)) : α = β :=
  LinearMap.ext fun t => by
    induction t using TensorProduct.inductionOn with
    | add p q hp hq => simp [hp, hq]
    | tmul a m => exact h a m

/-- Two `S`-linear maps out of `S ⊗[R] (M ⊗[R] N)` agree on `a ⊗ₜ t` for all `t` as soon as they
agree on the elements `a ⊗ₜ (m ⊗ₜ n)`. -/
private theorem apply_tmul_eq_of_tmul_tmul {R S : Type w} [CommRing R] [CommRing S] [Algebra R S]
    {M N P : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] {α β : (S ⊗[R] (M ⊗[R] N)) →ₗ[S] P} {a : S}
    (h : ∀ (m : M) (n : N), α (a ⊗ₜ (m ⊗ₜ n)) = β (a ⊗ₜ (m ⊗ₜ n))) (t : M ⊗[R] N) :
    α (a ⊗ₜ t) = β (a ⊗ₜ t) := by
  induction t using TensorProduct.inductionOn with
  | add p q hp hq => simp [tmul_add, hp, hq]
  | tmul m n => exact h m n

/-- Two `S`-linear maps out of `S ⊗[R] (M ⊗[R] N)` agree as soon as they agree on the
elements `a ⊗ₜ (m ⊗ₜ n)`. -/
theorem linearMap_ext_tmul_tmul {R S : Type w} [CommRing R] [CommRing S] [Algebra R S]
    {M N P : Type w} [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    [AddCommGroup P] [Module S P] {α β : (S ⊗[R] (M ⊗[R] N)) →ₗ[S] P}
    (h : ∀ (a : S) (m : M) (n : N), α (a ⊗ₜ (m ⊗ₜ n)) = β (a ⊗ₜ (m ⊗ₜ n))) : α = β :=
  linearMap_ext_tmul_aux fun a => apply_tmul_eq_of_tmul_tmul (h a)

end Ext

/-! ## The comparison isomorphism -/

section Comparison

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)
  (A B : PresheafOfModules.{w} (ringPresheaf O₁))

/-- The comparison isomorphism `O₂(X) ⊗_{O₁(X)} (A(X) ⊗_{O₁(X)} B(X)) ≅
(O₂(X) ⊗_{O₁(X)} A(X)) ⊗_{O₂(X)} (O₂(X) ⊗_{O₁(X)} B(X))` on sections over a fixed object.
This is Mathlib's `TensorProduct.AlgebraTensorModule.distribBaseChange`, i.e. the comparison
isomorphism of the monoidal structure on `ModuleCat.extendScalars`. -/
def changeOfRingsTensorAppIso (X : Cᵒᵖ) :
    (changeOfRingsObj θ (A ⊗ B)).obj X ≅
      ((changeOfRingsObj θ A) ⊗ (changeOfRingsObj θ B)).obj X :=
  letI := (θ.app X).hom.toAlgebra
  (TensorProduct.AlgebraTensorModule.distribBaseChange (O₁.obj X) (O₂.obj X)
    (A.obj X) (B.obj X)).toModuleIso

/-- The comparison isomorphism is compatible with the restriction maps of the presheaves. The
only fact used is that the restriction map of `O₂` preserves `1`. -/
theorem changeOfRingsTensorAppIso_naturality {X Y : Cᵒᵖ} (f : X ⟶ Y) :
    (changeOfRingsObj θ (A ⊗ B)).map f ≫
        (ModuleCat.restrictScalars ((ringPresheaf O₂).map f).hom).map
          (changeOfRingsTensorAppIso θ A B Y).hom =
      (changeOfRingsTensorAppIso θ A B X).hom ≫
        ((changeOfRingsObj θ A) ⊗ (changeOfRingsObj θ B)).map f := by
  let : Algebra ((ringPresheaf O₁).obj X) ((ringPresheaf O₂).obj X) := (θ.app X).hom.toAlgebra
  let : Algebra (O₁.obj X) ((ringPresheaf O₂).obj X) := (θ.app X).hom.toAlgebra
  let : Algebra ((ringPresheaf O₁).obj Y) ((ringPresheaf O₂).obj Y) := (θ.app Y).hom.toAlgebra
  let : Algebra (O₁.obj Y) ((ringPresheaf O₂).obj Y) := (θ.app Y).hom.toAlgebra
  refine ModuleCat.hom_ext (linearMap_ext_tmul_tmul fun a x y => ?_)
  have h1 : ((ringPresheaf O₂).map f).hom (1 : (ringPresheaf O₂).obj X) = 1 := map_one _
  change ((((ringPresheaf O₂).map f).hom a) ⊗ₜ[(ringPresheaf O₁).obj Y]
          (show A.obj Y from A.map f x)) ⊗ₜ[(ringPresheaf O₂).obj Y]
        ((1 : (ringPresheaf O₂).obj Y) ⊗ₜ[(ringPresheaf O₁).obj Y]
          (show B.obj Y from B.map f y)) =
      ((((ringPresheaf O₂).map f).hom a) ⊗ₜ[(ringPresheaf O₁).obj Y]
          (show A.obj Y from A.map f x)) ⊗ₜ[(ringPresheaf O₂).obj Y]
        ((((ringPresheaf O₂).map f).hom 1) ⊗ₜ[(ringPresheaf O₁).obj Y]
          (show B.obj Y from B.map f y))
  rw [h1]

/-- **Base change of a tensor product of presheaves of modules.** The change-of-rings functor
of Tag 03CU carries the objectwise tensor product over `O₁` to the objectwise tensor product
over `O₂`: `O₂ ⊗_{O₁} (A ⊗_{O₁} B) ≅ (O₂ ⊗_{O₁} A) ⊗_{O₂} (O₂ ⊗_{O₁} B)`. -/
def changeOfRingsTensorObjIso :
    changeOfRingsObj θ (A ⊗ B) ≅ (changeOfRingsObj θ A) ⊗ (changeOfRingsObj θ B) :=
  PresheafOfModules.isoMk (changeOfRingsTensorAppIso θ A B)
    fun {_ _} f => changeOfRingsTensorAppIso_naturality θ A B f

end Comparison

/-! ## Naturality in the two module arguments -/

section Naturality

variable {C : Type u} [Category.{v} C] {O₁ O₂ : Cᵒᵖ ⥤ CommRingCat.{w}} (θ : O₁ ⟶ O₂)

/-- The comparison isomorphism is natural in both module arguments. -/
theorem changeOfRingsTensorObjIso_naturality
    {A₁ A₂ B₁ B₂ : PresheafOfModules.{w} (ringPresheaf O₁)} (u : A₁ ⟶ A₂) (v : B₁ ⟶ B₂) :
    (changeOfRings θ).map (u ⊗ₘ v) ≫ (changeOfRingsTensorObjIso θ A₂ B₂).hom =
      (changeOfRingsTensorObjIso θ A₁ B₁).hom ≫
        ((changeOfRings θ).map u ⊗ₘ (changeOfRings θ).map v) := by
  refine PresheafOfModules.hom_ext fun X => ?_
  let : Algebra ((ringPresheaf O₁).obj X) ((ringPresheaf O₂).obj X) := (θ.app X).hom.toAlgebra
  let : Algebra (O₁.obj X) ((ringPresheaf O₂).obj X) := (θ.app X).hom.toAlgebra
  refine ModuleCat.hom_ext (linearMap_ext_tmul_tmul fun _ _ _ => ?_)
  rfl

end Naturality

end DCAG.PresheafOfModules.ChangeOfRings

end
