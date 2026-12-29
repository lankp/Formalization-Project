/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorAssoc

/-!
# The tensor product of complexes of bimodules over the middle ring

Let `D` be the pushout of the homomorphisms `j : B → C₁` and `a' : B → C₂` of commutative rings.
For complexes `P` of `C₁`-modules and `Q` of `C₂`-modules, the complex `(D ⊗_{C₁} P) ⊗_D (D ⊗_{C₂}
Q)` is the tensor product `P ⊗_B Q`: this file constructs the isomorphism, which sends `x ⊗ y` to
`(1 ⊗ x) ⊗ (1 ⊗ y)` and is linear over every ring `A` acting through `C₁`.

## Main definitions

* `CochainComplex.ExtendScalars.restrictTensorLeftActionIso`: the isomorphism.

## Main results

* `CochainComplex.ExtendScalars.restrictTensorLeftActionIso_hom_f_mk`: its value on elements.
-/

@[expose] public section

open CategoryTheory MonoidalCategory ModuleCat

open scoped TensorProduct

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.KFlatBifunctor

variable {A B C₁ C₂ E D : Type u} [CommRing A] [CommRing B] [CommRing C₁] [CommRing C₂]
  [CommRing E] [CommRing D] {a : A →+* C₁} {j : B →+* C₁} {a' : B →+* C₂} {i₁ : C₁ →+* D}
  {i₂ : C₂ →+* D} {a'' : A →+* E} {e : E →+* D}
  (hsq : IsPushout (CommRingCat.ofHom a') (CommRingCat.ofHom j) (CommRingCat.ofHom i₂)
    (CommRingCat.ofHom i₁))
  (ha : i₁.comp a = e.comp a'')
  (P : CochainComplex (ModuleCat.{u} C₁) ℤ) (Q : CochainComplex (ModuleCat.{u} C₂) ℤ)

/-- The base change isomorphism `C₁ ⊗_B Q ≅ D ⊗_{C₂} Q` of complexes of `C₁`-modules. -/
def extendRestrictScalarsComplexIso :
    (mapCochainComplex j).obj (((ModuleCat.restrictScalars.{u, u, u} a').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q) ≅
      ((ModuleCat.restrictScalars.{u, u, u} i₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((mapCochainComplex i₂).obj Q) :=
  (NatIso.mapHomologicalComplex (extendScalarsBaseChangeIso a' j i₂ i₁ hsq)
    (ComplexShape.up ℤ)).app Q

/-- The base change isomorphism `C₁ ⊗_B Q ≅ D ⊗_{C₂} Q` of complexes sends `1 ⊗ y` to `1 ⊗ y`. -/
lemma extendRestrictScalarsComplexIso_hom_f_mk (q : ℤ) (y : Q.X q) :
    (extendRestrictScalarsComplexIso hsq Q).hom.f q
        (ExtendScalars.mk j 1 (show (ModuleCat.restrictScalars.{u, u, u} a').obj (Q.X q) from y)) =
      ExtendScalars.mk i₂ 1 y :=
  (extendScalarsBaseChangeIso_hom_app_mk a' j i₂ i₁ hsq (Q.X q) 1 y).trans
    (congrArg (fun d ↦ ExtendScalars.mk i₂ d y) (map_one i₁))

/-- The isomorphism of complexes of `A`-modules between `P ⊗_B Q`, formed with the action of `B` on
`Q` through `a'`, and `(D ⊗_{C₁} P) ⊗_D (D ⊗_{C₂} Q)`. -/
def restrictTensorLeftActionIso :
    restrictTensor a j P (((ModuleCat.restrictScalars.{u, u, u} a').mapHomologicalComplex
        (ComplexShape.up ℤ)).obj Q) ≅
      ((ModuleCat.restrictScalars.{u, u, u} a'').mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (restrictTensor e i₂ ((mapCochainComplex i₁).obj P) Q) :=
  ((ModuleCat.restrictScalars.{u, u, u} a).mapHomologicalComplex (ComplexShape.up ℤ)).mapIso
      (((totalBifunctor (curriedTensor (ModuleCat.{u} C₁))).obj P).mapIso
          (extendRestrictScalarsComplexIso hsq Q) ≪≫
        leftProjectionIso i₁ P ((mapCochainComplex i₂).obj Q)) ≪≫
    ((NatIso.mapHomologicalComplex
        (RingTheory.TorIndependence.restrictSquareIso.{u, u, u, u, u} a'' a e i₁ ha.symm)
        (ComplexShape.up ℤ)).app (totalComplex (curriedTensor (ModuleCat.{u} D))
          ((mapCochainComplex i₁).obj P) ((mapCochainComplex i₂).obj Q))).symm

/-- The isomorphism between `P ⊗_B Q` and `(D ⊗_{C₁} P) ⊗_D (D ⊗_{C₂} Q)` sends `x ⊗ y` to
`(1 ⊗ x) ⊗ (1 ⊗ y)`. -/
lemma restrictTensorLeftActionIso_hom_f_mk (p q n : ℤ) (hn : p + q = n) (x : P.X p) (y : Q.X q) :
    (restrictTensorLeftActionIso hsq ha P Q).hom.f n (restrictTensorMk a j P
        (((ModuleCat.restrictScalars.{u, u, u} a').mapHomologicalComplex
          (ComplexShape.up ℤ)).obj Q) p q n hn x y) =
      restrictTensorMk e i₂ ((mapCochainComplex i₁).obj P) Q p q n hn (ExtendScalars.mk i₁ 1 x)
        y := by
  let φ := (extendRestrictScalarsComplexIso hsq Q).hom
  let z := ExtendScalars.mk j 1 (show (ModuleCat.restrictScalars.{u, u, u} a').obj (Q.X q) from y)
  have h₁ := congrArg (fun u ↦ u (x ⊗ₜ[C₁] z)) (ιTensorObj_comp_map_right_f P φ p q n hn)
  have h₂ : φ.f q z = ExtendScalars.mk i₂ 1 y := extendRestrictScalarsComplexIso_hom_f_mk hsq Q q y
  have h₃ := leftProjectionIso_hom_f_mk i₁ P ((mapCochainComplex i₂).obj Q) p q n hn x
    (ExtendScalars.mk i₂ 1 y)
  exact (congrArg ((leftProjectionIso i₁ P ((mapCochainComplex i₂).obj Q)).hom.f n)
    (h₁.trans (congrArg (fun u ↦ HomologicalComplex.ιTensorObj P
      (((ModuleCat.restrictScalars i₁).mapHomologicalComplex (ComplexShape.up ℤ)).obj
        ((mapCochainComplex i₂).obj Q)) p q n hn (x ⊗ₜ[C₁] u)) h₂))).trans h₃

end CochainComplex.ExtendScalars
