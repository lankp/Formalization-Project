/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Preliminaries.CommutativeAlgebra.CategoryOfModules.BaseChange

/-!
# Extension of scalars and the monoidal structure of modules

For a commutative ring `A` and a commutative `A`-algebra `R`, extension of scalars from `A` to
`R` followed by restriction to `A` is the functor `R ⊗ -` of the monoidal category of
`A`-modules.

## Main definitions

* `ModuleCat.tensorLeftIsoExtendRestrictScalars`: the natural isomorphism
  `extendScalars (algebraMap A R) ⋙ restrictScalars (algebraMap A R) ≅ tensorLeft (of A R)`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace ModuleCat

variable (A R : Type u) [CommRing A] [CommRing R] [Algebra A R]

/-- The identification of `(extendScalars (algebraMap A R)).obj Y` with `R ⊗[A] Y` is compatible
with the actions of `A`. -/
lemma ExtendScalars.algebraMapEquiv_algebraMap_smul (Y : ModuleCat.{u} A) (a : A)
    (z : (extendScalars.{u, u, u} (algebraMap A R)).obj Y) :
    ExtendScalars.algebraMapEquiv Y (algebraMap A R a • z) =
      a • ExtendScalars.algebraMapEquiv Y z := by
  induction z using ExtendScalars.induction_on with
  | mk r y =>
    rw [ExtendScalars.smul_mk, ExtendScalars.algebraMapEquiv_mk,
      ExtendScalars.algebraMapEquiv_mk, TensorProduct.smul_tmul', Algebra.smul_def]
  | add x y hx hy => rw [smul_add, map_add, map_add, smul_add, hx, hy]

/-- The identification of `(extendScalars (algebraMap A R)).obj Y` with `R ⊗[A] Y` is natural in
`Y`. -/
lemma ExtendScalars.algebraMapEquiv_map (Y Y' : ModuleCat.{u} A) (g : Y ⟶ Y')
    (z : (extendScalars.{u, u, u} (algebraMap A R)).obj Y) :
    ExtendScalars.algebraMapEquiv Y' ((extendScalars.{u, u, u} (algebraMap A R)).map g z) =
      (ModuleCat.of A R ◁ g) (ExtendScalars.algebraMapEquiv Y z) := by
  induction z using ExtendScalars.induction_on with
  | mk r y =>
    rw [ExtendScalars.map_mk, ExtendScalars.algebraMapEquiv_mk, ExtendScalars.algebraMapEquiv_mk]
    exact (ModuleCat.MonoidalCategory.whiskerLeft_apply (ModuleCat.of A R) g r y).symm
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]

/-- For an `A`-algebra `R` and an `A`-module `Y`, the `A`-module underlying
`(extendScalars (algebraMap A R)).obj Y` is `R ⊗[A] Y`. -/
def ExtendScalars.algebraMapLinearEquiv (Y : ModuleCat.{u} A) :
    (restrictScalars.{u, u, u} (algebraMap A R)).obj
        ((extendScalars.{u, u, u} (algebraMap A R)).obj Y) ≃ₗ[A] R ⊗[A] Y :=
  AddEquiv.toLinearEquiv
    (M := (restrictScalars.{u, u, u} (algebraMap A R)).obj
        ((extendScalars.{u, u, u} (algebraMap A R)).obj Y))
    (ExtendScalars.algebraMapEquiv Y) (ExtendScalars.algebraMapEquiv_algebraMap_smul A R Y)

/-- For an `A`-algebra `R` and an `A`-module `Y`, the restriction to `A` of the extension of
scalars of `Y` to `R` is the tensor product `R ⊗ Y` of the monoidal category of `A`-modules. -/
def tensorLeftIsoExtendRestrictScalarsApp (Y : ModuleCat.{u} A) :
    (restrictScalars.{u, u, u} (algebraMap A R)).obj
        ((extendScalars.{u, u, u} (algebraMap A R)).obj Y) ≅ ModuleCat.of A R ⊗ Y :=
  LinearEquiv.toModuleIso (X₂ := ModuleCat.of A R ⊗ Y) (ExtendScalars.algebraMapLinearEquiv A R Y)

/-- For an `A`-algebra `R` and an `A`-module `Y`, the isomorphism of `A`-modules from the extension
of scalars of `Y` to `R` to the tensor product `R ⊗ Y` is the identification
`ExtendScalars.algebraMapEquiv` of the underlying additive groups. -/
lemma tensorLeftIsoExtendRestrictScalarsApp_hom_apply (Y : ModuleCat.{u} A)
    (z : (extendScalars.{u, u, u} (algebraMap A R)).obj Y) :
    (tensorLeftIsoExtendRestrictScalarsApp A R Y).hom z = ExtendScalars.algebraMapEquiv Y z :=
  rfl

/-- For an `A`-algebra `R`, extension of scalars to `R` followed by restriction to `A` is the
functor `R ⊗ -` of the monoidal category of `A`-modules. -/
def tensorLeftIsoExtendRestrictScalars :
    extendScalars.{u, u, u} (algebraMap A R) ⋙ restrictScalars.{u, u, u} (algebraMap A R) ≅
      tensorLeft (ModuleCat.of A R) :=
  NatIso.ofComponents (tensorLeftIsoExtendRestrictScalarsApp A R) fun {Y Y'} g ↦ by
    ext z
    exact ExtendScalars.algebraMapEquiv_map A R Y Y' g z

/-- The inverse of `tensorLeftIsoExtendRestrictScalars` sends `r ⊗ y` to the pure tensor `r ⊗ y`
of the extension of scalars. -/
lemma tensorLeftIsoExtendRestrictScalars_inv_app_tmul (Y : ModuleCat.{u} A) (r : R) (y : Y) :
    (tensorLeftIsoExtendRestrictScalars A R).inv.app Y (r ⊗ₜ[A] y) =
      ExtendScalars.mk (algebraMap A R) r y :=
  congrArg (fun φ : (extendScalars.{u, u, u} (algebraMap A R) ⋙
      restrictScalars.{u, u, u} (algebraMap A R)).obj Y ⟶ _ ↦
        φ (ExtendScalars.mk (algebraMap A R) r y))
    ((tensorLeftIsoExtendRestrictScalars A R).app Y).hom_inv_id

end ModuleCat
