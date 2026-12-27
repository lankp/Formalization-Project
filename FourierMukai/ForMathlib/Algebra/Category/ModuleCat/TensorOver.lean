/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Category.ModuleCat.RetractTensor
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower

/-!
# The tensor product over one ring with the action of another

Let `a : A → C` and `j : R → C` be homomorphisms of commutative rings.  A `C`-module `Y` is a module
over `R` through `j` and over `A` through `a`, and the two actions commute.  For an `R`-module `M`
the tensor product `Y ⊗_R M` over the first action is therefore a module over `A` through the
second. It is isomorphic to `Y ⊗_C (C ⊗_R M)`, naturally in `Y` and `M`.

For `C = R ⊗_k R` and the two inclusions `R → R ⊗_k R`, a `C`-module is an `R`-bimodule over `k`,
and `Y ⊗_R M` is the tensor product over the right action with its left action.

## Main definitions

* `ModuleCat.tensorOver`: the bifunctor `(Y, M) ↦ Y ⊗_R M` with values in `A`-modules.
* `ModuleCat.tensorOverIso`: the isomorphism `Y ⊗_R M ≅ Y ⊗_C (C ⊗_R M)` of bifunctors.

## Main results

* `ModuleCat.tensorOverIso_hom_app_app_tmul`: the isomorphism sends `y ⊗ m` to `y ⊗ (1 ⊗ m)`.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open scoped TensorProduct

universe u

noncomputable section

namespace ModuleCat

variable {A C R : Type u} [CommRing A] [CommRing C] [CommRing R] (a : A →+* C) (j : R →+* C)

/-- The `A`-module structure through `a : A → C` on a `C`-module, regarded as an `R`-module through
`j : R → C`.  An abbreviation, so that it unfolds when it is declared as an instance. -/
abbrev moduleRestrictScalarsObj (Y : ModuleCat.{u} C) :
    Module A ((restrictScalars.{u, u, u} j).obj Y) :=
  inferInstanceAs (Module A ((restrictScalars.{u, u, u} a).obj Y))

/-- The actions of `A` and `R` on a `C`-module commute. -/
lemma smulCommClass_restrictScalarsObj (Y : ModuleCat.{u} C) :
    letI := moduleRestrictScalarsObj a j Y
    SMulCommClass R A ((restrictScalars.{u, u, u} j).obj Y) :=
  letI := moduleRestrictScalarsObj a j Y
  ⟨fun r x y ↦ smul_comm (j r) (a x) (show Y from y)⟩

/-- For a `C`-module `Y` and an `R`-module `M`, the tensor product `Y ⊗_R M` as an `A`-module,
with `x • (y ⊗ m) = (a x • y) ⊗ m`. -/
def tensorOverObj (Y : ModuleCat.{u} C) (M : ModuleCat.{u} R) : ModuleCat.{u} A :=
  letI := moduleRestrictScalarsObj a j Y
  haveI := smulCommClass_restrictScalarsObj a j Y
  ModuleCat.of A ((restrictScalars.{u, u, u} j).obj Y ⊗[R] M)

/-- The pure tensor `y ⊗ m` of `Y ⊗_R M`. -/
def tensorOverMk {Y : ModuleCat.{u} C} {M : ModuleCat.{u} R} (y : Y) (m : M) :
    tensorOverObj a j Y M :=
  letI := moduleRestrictScalarsObj a j Y
  show (restrictScalars.{u, u, u} j).obj Y ⊗[R] M from
    (show (restrictScalars.{u, u, u} j).obj Y from y) ⊗ₜ[R] m

/-- The ring `A` acts on the pure tensors of `Y ⊗_R M` through the homomorphism `a : A → C` and the
`C`-module `Y`: `x • (y ⊗ m) = (a x • y) ⊗ m`. -/
lemma smul_tensorOverMk {Y : ModuleCat.{u} C} {M : ModuleCat.{u} R} (x : A) (y : Y) (m : M) :
    x • tensorOverMk a j y m = tensorOverMk a j (a x • y) m :=
  rfl

/-- The tensor product `Y ⊗_R M` is balanced over `R`, which acts on the `C`-module `Y` through
`j : R → C`: `y ⊗ (r • m) = (j r • y) ⊗ m`. -/
lemma tensorOverMk_smul {Y : ModuleCat.{u} C} {M : ModuleCat.{u} R} (r : R) (y : Y) (m : M) :
    tensorOverMk a j y (r • m) = tensorOverMk a j (j r • y) m :=
  (TensorProduct.smul_tmul r (show (restrictScalars.{u, u, u} j).obj Y from y) m).symm

/-- Every element of `Y ⊗_R M` is a sum of pure tensors. -/
@[elab_as_elim]
lemma tensorOver_induction_on {Y : ModuleCat.{u} C} {M : ModuleCat.{u} R}
    {motive : tensorOverObj a j Y M → Prop} (z : tensorOverObj a j Y M)
    (mk : ∀ y m, motive (tensorOverMk a j y m))
    (add : ∀ x y, motive x → motive y → motive (x + y)) : motive z :=
  TensorProduct.inductionOn z mk add

/-- The morphism `Y ⊗_R M ⟶ Y' ⊗_R M'` of `A`-modules induced by `Y ⟶ Y'` and `M ⟶ M'`. -/
def tensorOverMap {Y Y' : ModuleCat.{u} C} {M M' : ModuleCat.{u} R} (f : Y ⟶ Y') (g : M ⟶ M') :
    tensorOverObj a j Y M ⟶ tensorOverObj a j Y' M' :=
  letI t := TensorProduct.map ((restrictScalars.{u, u, u} j).map f).hom g.hom
  ofHom (X := tensorOverObj a j Y M) (Y := tensorOverObj a j Y' M')
    { toFun := t
      map_add' := map_add t
      map_smul' := fun x z ↦ by
        induction z using tensorOver_induction_on with
        | mk y m =>
          exact congrArg (fun y' ↦ tensorOverMk a j (Y := Y') y' (g m)) (f.hom.map_smul (a x) y)
        | add z w hz hw =>
          exact (congrArg t (smul_add x z w)).trans ((map_add t _ _).trans
            ((congrArg₂ (· + ·) hz hw).trans
              ((smul_add (A := tensorOverObj a j Y' M') x _ _).symm.trans
              (congrArg (fun v : tensorOverObj a j Y' M' ↦ x • v) (map_add t z w).symm)))) }

/-- The morphism `Y ⊗_R M ⟶ Y' ⊗_R M'` induced by `f : Y ⟶ Y'` and `g : M ⟶ M'` sends `y ⊗ m` to
`f y ⊗ g m`. -/
@[simp]
lemma tensorOverMap_mk {Y Y' : ModuleCat.{u} C} {M M' : ModuleCat.{u} R} (f : Y ⟶ Y')
    (g : M ⟶ M') (y : Y) (m : M) :
    tensorOverMap a j f g (tensorOverMk a j y m) = tensorOverMk a j (f y) (g m) :=
  rfl

variable {a j} in
/-- Two morphisms from `Y ⊗_R M` which agree on pure tensors are equal. -/
lemma tensorOver_hom_ext {Y : ModuleCat.{u} C} {M : ModuleCat.{u} R} {Z : ModuleCat.{u} A}
    {f g : tensorOverObj a j Y M ⟶ Z}
    (h : ∀ y m, f (tensorOverMk a j y m) = g (tensorOverMk a j y m)) : f = g := by
  ext z
  induction z using tensorOver_induction_on with
  | mk y m => exact h y m
  | add z w hz hw => rw [map_add, map_add, hz, hw]

/-- The bifunctor `(Y, M) ↦ Y ⊗_R M` from `C`-modules and `R`-modules to `A`-modules. -/
@[simps]
def tensorOver : ModuleCat.{u} C ⥤ ModuleCat.{u} R ⥤ ModuleCat.{u} A where
  obj Y :=
    { obj M := tensorOverObj a j Y M
      map g := tensorOverMap a j (𝟙 Y) g
      map_id _ := tensorOver_hom_ext fun _ _ ↦ rfl
      map_comp _ _ := tensorOver_hom_ext fun _ _ ↦ rfl }
  map f :=
    { app M := tensorOverMap a j f (𝟙 M)
      naturality _ _ _ := tensorOver_hom_ext fun _ _ ↦ rfl }
  map_id _ := NatTrans.ext (funext fun _ ↦ tensorOver_hom_ext fun _ _ ↦ rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ ↦ tensorOver_hom_ext fun _ _ ↦ rfl)

/-- The bifunctor `(Y, M) ↦ Y ⊗_C (C ⊗_R M)` from `C`-modules and `R`-modules to `A`-modules. -/
def tensorExtendOver : ModuleCat.{u} C ⥤ ModuleCat.{u} R ⥤ ModuleCat.{u} A :=
  curriedTensor (ModuleCat.{u} C) ⋙ (Functor.whiskeringLeft _ _ _).obj (extendScalars.{u, u, u} j) ⋙
    (Functor.whiskeringRight _ _ _).obj (restrictScalars.{u, u, u} a)

/-- For a fixed `C`-module `Y`, the bifunctor `(Y, M) ↦ Y ⊗_C (C ⊗_R M)` sends a morphism
`g : M ⟶ M'` to the tensor product of the identity of `Y` with the extension of scalars of `g`,
restricted to `A`. -/
lemma tensorExtendOver_obj_map (Y : ModuleCat.{u} C) {M M' : ModuleCat.{u} R} (g : M ⟶ M') :
    ((tensorExtendOver a j).obj Y).map g =
      (restrictScalars.{u, u, u} a).map (Y ◁ (extendScalars.{u, u, u} j).map g) :=
  rfl

/-- The bifunctor `(Y, M) ↦ Y ⊗_C (C ⊗_R M)` sends a morphism `f : Y ⟶ Y'` to the natural
transformation that is at `M` the tensor product of `f` with the identity of `C ⊗_R M`, restricted
to `A`. -/
lemma tensorExtendOver_map_app {Y Y' : ModuleCat.{u} C} (f : Y ⟶ Y') (M : ModuleCat.{u} R) :
    ((tensorExtendOver a j).map f).app M =
      (restrictScalars.{u, u, u} a).map (f ▷ (extendScalars.{u, u, u} j).obj M) :=
  rfl

/-- The isomorphism `Y ⊗_R M ≅ Y ⊗_C (C ⊗_R M)` of `A`-modules, `y ⊗ m ↦ y ⊗ (1 ⊗ m)`: Mathlib's
`TensorProduct.AlgebraTensorModule.cancelBaseChange`. -/
def tensorOverObjIso (Y : ModuleCat.{u} C) (M : ModuleCat.{u} R) :
    tensorOverObj a j Y M ≅ ((tensorExtendOver a j).obj Y).obj M :=
  letI := j.toAlgebra
  letI : Module R Y := inferInstanceAs (Module R ((restrictScalars.{u, u, u} j).obj Y))
  haveI : IsScalarTower R C Y := ⟨fun r c y ↦ mul_smul (j r) c y⟩
  letI e := (TensorProduct.AlgebraTensorModule.cancelBaseChange R C C Y M).symm
  letI e' : tensorOverObj a j Y M ≃ₗ[A] ((tensorExtendOver a j).obj Y).obj M :=
    { e with map_smul' := fun x z ↦ e.map_smul (a x) z }
  e'.toModuleIso

/-- The isomorphism `Y ⊗_R M ≅ Y ⊗_C (C ⊗_R M)` of `A`-modules, natural in the `C`-module `Y` and
the `R`-module `M`. -/
def tensorOverIso : tensorOver a j ≅ tensorExtendOver a j :=
  NatIso.ofComponents (fun Y ↦ NatIso.ofComponents (tensorOverObjIso a j Y)
    fun _ ↦ tensorOver_hom_ext fun _ _ ↦ rfl)
    fun _ ↦ NatTrans.ext (funext fun _ ↦ tensorOver_hom_ext fun _ _ ↦ rfl)

/-- The isomorphism `Y ⊗_R M ≅ Y ⊗_C (C ⊗_R M)` sends `y ⊗ m` to `y ⊗ (1 ⊗ m)`. -/
lemma tensorOverIso_hom_app_app_tmul {Y : ModuleCat.{u} C} {M : ModuleCat.{u} R} (y : Y) (m : M) :
    ((tensorOverIso a j).hom.app Y).app M (tensorOverMk a j y m) = ExtendScalars.tmulOne j y m :=
  rfl

/-- The bifunctor `(Y, M) ↦ Y ⊗_R M` is additive in `Y`. -/
instance instAdditiveTensorOver : (tensorOver a j).Additive where
  map_add := NatTrans.ext (funext fun _ ↦ tensorOver_hom_ext fun _ _ ↦
    TensorProduct.add_tmul _ _ _)

/-- The bifunctor `(Y, M) ↦ Y ⊗_R M` is additive in `M`. -/
instance instAdditiveTensorOverObj (Y : ModuleCat.{u} C) : ((tensorOver a j).obj Y).Additive where
  map_add := tensorOver_hom_ext fun _ _ ↦ TensorProduct.tmul_add _ _ _

end ModuleCat
