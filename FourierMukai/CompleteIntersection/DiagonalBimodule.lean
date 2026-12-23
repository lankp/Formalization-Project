/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.RingTheory.TensorProduct.DiagonalIdeal
import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.RingTheory.TensorProduct.Maps
import StacksFrontier.CategoryTheory.Shift.CommShiftTwoPostcomp
import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.Homology.Tor.DerivedTensor

/-!
# The diagonal bimodule and the tensor product over the right action

Let `k` be a commutative ring and `R` a commutative `k`-algebra.  A module over `R ⊗[k] R` is an
`R`-bimodule over `k`.  This file defines the diagonal bimodule `R`, as a module and as an object
of the derived category `D(R ⊗[k] R)`, and the functor `(P, M) ↦ P ⊗ᴸ_R M` from
`D(R ⊗[k] R) × D(R)` to `D(R)` that tensors a bimodule with a module over the right action and
keeps the left action.

## Main definitions

* `FourierMukai.CompleteIntersection.diagonalModule`: `R` as a module over `R ⊗[k] R` through
  the multiplication `R ⊗[k] R → R`.
* `FourierMukai.CompleteIntersection.diagonalRestrict`: an `R`-module as a diagonal bimodule, in
  degree `0` of `D(R ⊗[k] R)`.
* `FourierMukai.CompleteIntersection.diagonal`: the diagonal bimodule in `D(R ⊗[k] R)`.
* `FourierMukai.CompleteIntersection.tensorExtend`: the functor
  `(P, M) ↦ P ⊗ᴸ_{R ⊗[k] R} Lι₂^* M` with values in `D(R ⊗[k] R)`.
* `FourierMukai.CompleteIntersection.bimoduleTensor`: the functor `(P, M) ↦ P ⊗ᴸ_R M`.

## Implementation notes

With `ι₁, ι₂ : R → R ⊗[k] R` the two inclusions, `P ⊗ᴸ_R M` is defined as the restriction along
`ι₁` of `P ⊗ᴸ_{R ⊗[k] R} Lι₂^* M`.  On `Spec R` this is the integral transform
$\mathbf R(\pi_1)_*(P \otimes^{\mathbf L} \mathbf L(\pi_2)^* M)$ of [Lan26l, Notation 4.1].  It
is the derived functor of the tensor product `P ⊗_R M` over the right action of `R` on `P`, computed
by K-flat complexes `M`: `isIso_bimoduleTensorToRightTensor_app_app`.  The derived tensor product
and the derived extension of scalars are AxiomMath's
(`CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor`, Stacks 0BYI, and
`CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars`, Stacks 06Y5).

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Notation 4.1.
-/

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace FourierMukai.CompleteIntersection

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable (k R : Type u) [CommRing k] [CommRing R] [Algebra k R]

/-- The diagonal bimodule: `R` as a module over `R ⊗[k] R` through the multiplication
`R ⊗[k] R → R`. -/
def diagonalModule : ModuleCat.{u} (R ⊗[k] R) :=
  (ModuleCat.restrictScalars (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).obj
    (ModuleCat.of R R)

/-- The underlying additive group of the diagonal bimodule is `R`. -/
def diagonalModuleEquiv : diagonalModule k R ≃+ R :=
  AddEquiv.refl R

variable {k R} in
@[simp]
lemma diagonalModuleEquiv_smul (x : R ⊗[k] R) (m : diagonalModule k R) :
    diagonalModuleEquiv k R (x • m) =
      Algebra.TensorProduct.lmul' k (S := R) x * diagonalModuleEquiv k R m :=
  rfl

variable {k R} in
lemma diagonalModuleEquiv_symm_mul (x : R ⊗[k] R) (r : R) :
    (diagonalModuleEquiv k R).symm (Algebra.TensorProduct.lmul' k (S := R) x * r) =
      x • (diagonalModuleEquiv k R).symm r :=
  rfl

section Map

variable {k} {A B : Type u} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B] (g : A →ₐ[k] B)

lemma diagonalModuleEquiv_symm_map_smul (x : A ⊗[k] A) (a : diagonalModule k A) :
    (diagonalModuleEquiv k B).symm (g (diagonalModuleEquiv k A (x • a))) =
      Algebra.TensorProduct.map g g x •
        (diagonalModuleEquiv k B).symm (g (diagonalModuleEquiv k A a)) := by
  rw [diagonalModuleEquiv_smul, map_mul, ← Algebra.TensorProduct.lmul'_map,
    diagonalModuleEquiv_symm_mul]

/-- A homomorphism `g : A → B` of `k`-algebras, as a morphism of `A ⊗[k] A`-modules from the
diagonal bimodule `A` to the diagonal bimodule `B`. -/
def diagonalModuleMap :
    diagonalModule k A ⟶
      (ModuleCat.restrictScalars.{u, u, u} (Algebra.TensorProduct.map g g).toRingHom).obj
        (diagonalModule k B) :=
  ModuleCat.ofHom (X := diagonalModule k A)
    (Y := (ModuleCat.restrictScalars.{u, u, u} (Algebra.TensorProduct.map g g).toRingHom).obj
      (diagonalModule k B))
    { toFun := fun a ↦ (diagonalModuleEquiv k B).symm (g (diagonalModuleEquiv k A a))
      map_add' := map_add (((diagonalModuleEquiv k B).symm.toAddMonoidHom.comp
        g.toRingHom.toAddMonoidHom).comp (diagonalModuleEquiv k A).toAddMonoidHom)
      map_smul' := diagonalModuleEquiv_symm_map_smul g }

lemma diagonalModuleMap_apply (a : diagonalModule k A) :
    diagonalModuleMap g a = (diagonalModuleEquiv k B).symm (g (diagonalModuleEquiv k A a)) :=
  rfl

end Map

/-- An `R`-module, seen as a module over `R ⊗[k] R` through the multiplication `R ⊗[k] R → R`,
in degree `0` of the derived category `D(R ⊗[k] R)`. -/
def diagonalRestrict : ModuleCat.{u} R ⥤ DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  ModuleCat.restrictScalars (Algebra.TensorProduct.lmul' k (S := R)).toRingHom ⋙
    DerivedCategory.singleFunctor _ 0

/-- The diagonal bimodule `R` as an object of `D(R ⊗[k] R)`, in degree `0`. -/
def diagonal : DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  (DerivedCategory.singleFunctor _ 0).obj (diagonalModule k R)

lemma diagonalRestrict_obj_of :
    (diagonalRestrict k R).obj (ModuleCat.of R R) = diagonal k R :=
  rfl

lemma diagonalRestrict_map {M N : ModuleCat.{u} R} (f : M ⟶ N) :
    (diagonalRestrict k R).map f = (DerivedCategory.singleFunctor _ 0).map
      ((ModuleCat.restrictScalars (Algebra.TensorProduct.lmul' k (S := R)).toRingHom).map f) :=
  rfl

/-- The functor `(P, M) ↦ P ⊗ᴸ_{R ⊗[k] R} Lι₂^* M` from `D(R ⊗[k] R) × D(R)` to `D(R ⊗[k] R)`:
the derived extension of scalars of `M` along the second inclusion `ι₂ : R → R ⊗[k] R`, tensored
with `P` over `R ⊗[k] R`. -/
def tensorExtend :
    DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) ⥤
      DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) :=
  CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R) ⋙
    (Functor.whiskeringLeft _ _ _).obj
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
        (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom).functor

/-- The functor `(P, M) ↦ P ⊗ᴸ_{R ⊗[k] R} Lι₂^* M` commutes with the shifts in both variables,
with the sign `(-1) ^ (p * q)`. -/
instance instCommShift₂IntTensorExtend : (tensorExtend k R).CommShift₂Int :=
  inferInstanceAs
    ((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R) ⋙
      (Functor.whiskeringLeft _ _ _).obj
        (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight (R := k) (A := R)
            (B := R)).toRingHom).functor).CommShift₂Int)

/-- The tensor product over the right action, `(P, M) ↦ P ⊗ᴸ_R M`, as a functor
`D(R ⊗[k] R) ⥤ D(R) ⥤ D(R)`: the derived extension of scalars of `M` along the second inclusion
`R → R ⊗[k] R`, tensored with `P` over `R ⊗[k] R`, restricted along the first inclusion. -/
def bimoduleTensor :
    DerivedCategory (ModuleCat.{u} (R ⊗[k] R)) ⥤
      DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (ModuleCat.{u} R) :=
  tensorExtend k R ⋙ (Functor.whiskeringRight _ _ _).obj
    (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
        (B := R)).toRingHom).mapDerivedCategory

lemma bimoduleTensor_obj (P : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    (bimoduleTensor k R).obj P = (tensorExtend k R).obj P ⋙
      (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
          (B := R)).toRingHom).mapDerivedCategory :=
  rfl

lemma bimoduleTensor_map {P P' : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))} (f : P ⟶ P') :
    (bimoduleTensor k R).map f = Functor.whiskerRight ((tensorExtend k R).map f)
      (ModuleCat.restrictScalars
        (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
          (B := R)).toRingHom).mapDerivedCategory :=
  rfl

/-- The tensor product over the right action commutes with the shifts in both variables, with
the sign `(-1) ^ (p * q)`: in particular each functor `M ↦ P ⊗ᴸ_R M` commutes with the shifts,
and so does each morphism `P ⊗ᴸ_R M ⟶ P' ⊗ᴸ_R M` induced by a morphism `P ⟶ P'`. -/
instance instCommShift₂IntBimoduleTensor : (bimoduleTensor k R).CommShift₂Int :=
  inferInstanceAs ((tensorExtend k R ⋙ (Functor.whiskeringRight _ _ _).obj
    (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
        (B := R)).toRingHom).mapDerivedCategory).CommShift₂Int)

/-- The functor `M ↦ P ⊗ᴸ_R M` is derived extension of scalars along the second inclusion,
then the derived tensor product with `P`, then restriction along the first inclusion. -/
def bimoduleTensorObjIso (P : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    (bimoduleTensor k R).obj P ≅
      (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
          (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom).functor ⋙
        (CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj P ⋙
        (ModuleCat.restrictScalars
          (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
            (B := R)).toRingHom).mapDerivedCategory :=
  Functor.associator _ _ _

instance (P : DerivedCategory (ModuleCat.{u} (R ⊗[k] R))) :
    NatTrans.CommShift (bimoduleTensorObjIso k R P).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift (Functor.associator
    (CochainComplex.DerivedExtensionScalars.totalDerivedExtensionScalars.{u, u, u}
      (Algebra.TensorProduct.includeRight (R := k) (A := R) (B := R)).toRingHom).functor
    ((CochainComplex.DerivedTensor.canonicalDerivedTensorProductFunctor (R ⊗[k] R)).obj P)
    (ModuleCat.restrictScalars
      (Algebra.TensorProduct.includeLeft (R := k) (S := k) (A := R)
        (B := R)).toRingHom).mapDerivedCategory).hom ℤ)

end FourierMukai.CompleteIntersection
