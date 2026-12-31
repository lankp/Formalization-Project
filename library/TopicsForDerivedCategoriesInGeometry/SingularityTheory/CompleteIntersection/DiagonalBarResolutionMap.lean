/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Resolution.BarResolutionMap
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.DiagonalBarResolution

/-!
# Functoriality of the two-sided bar resolution

A homomorphism `g : A → B` of commutative `k`-algebras induces a morphism from the two-sided
bar resolution of `A` to the two-sided bar resolution of `B`, linear over
`g ⊗ g : A ⊗[k] A → B ⊗[k] B`: on pure tensors it is
`a₀ ⊗ ⋯ ⊗ aₙ₊₁ ↦ g a₀ ⊗ ⋯ ⊗ g aₙ₊₁`.

## Main definitions

* `DCAG.CompleteIntersection.diagonalBarObjMap`: the maps between the terms of the
  augmented bar resolutions.
* `DCAG.CompleteIntersection.diagonalBarResolutionMap`: the morphism of complexes.

## Main results

* `DCAG.CompleteIntersection.diagonalBarObjMap_barZero`,
  `DCAG.CompleteIntersection.diagonalBarObjMap_barOne`: the formulas in degrees zero
  and one.
-/

@[expose] public section

open CategoryTheory

open scoped TensorProduct

universe u

noncomputable section

namespace DCAG.CompleteIntersection

open ModuleCat

variable {k A B : Type u} [CommRing k] [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
  (g : A →ₐ[k] B)

/-- The homomorphism `g ⊗ g` commutes with the second inclusions. -/
lemma map_comp_includeRight :
    (Algebra.TensorProduct.map g g).toRingHom.comp
        (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom =
      (Algebra.TensorProduct.includeRight (R := k) (A := B) (B := B)).toRingHom.comp
        g.toRingHom :=
  RingHom.ext fun a ↦ by simp

/-- The maps between the terms of the augmented two-sided bar resolutions of `A` and `B` induced
by a homomorphism `g : A → B` of `k`-algebras, linear over `g ⊗ g`. -/
def diagonalBarObjMap (n : ℕ) :
    barResolutionObj (Algebra.TensorProduct.includeRight (R := k) (A := A) (B := A)).toRingHom
        (diagonalModule k A) n ⟶
      (restrictScalars.{u, u, u} (Algebra.TensorProduct.map g g).toRingHom).obj
        (barResolutionObj (Algebra.TensorProduct.includeRight (R := k) (A := B)
          (B := B)).toRingHom (diagonalModule k B) n) :=
  barResolutionObjMap _ _ g.toRingHom (Algebra.TensorProduct.map g g).toRingHom
    (map_comp_includeRight g) (diagonalModuleMap g) n

/-- The morphism from the two-sided bar resolution of `A` to the two-sided bar resolution of
`B`, restricted to `A ⊗[k] A`, induced by a homomorphism `g : A → B` of `k`-algebras. -/
def diagonalBarResolutionMap :
    ModuleCat.barResolution (Algebra.TensorProduct.includeRight (R := k) (A := A)
      (B := A)).toRingHom
        (diagonalModule k A) ⟶
      ((restrictScalars.{u, u, u} (Algebra.TensorProduct.map g g).toRingHom).mapHomologicalComplex
        _).obj (ModuleCat.barResolution (Algebra.TensorProduct.includeRight (R := k) (A := B)
          (B := B)).toRingHom (diagonalModule k B)) :=
  barResolutionMap _ _ g.toRingHom (Algebra.TensorProduct.map g g).toRingHom
    (map_comp_includeRight g) (diagonalModuleMap g)

/-- The component of degree `n` of the morphism of two-sided bar resolutions induced by a
homomorphism of `k`-algebras is the map `diagonalBarObjMap` of index `n + 1` between the terms of
the augmented resolutions. -/
@[simp]
lemma diagonalBarResolutionMap_f (n : ℕ) :
    (diagonalBarResolutionMap g).f n = diagonalBarObjMap g (n + 1) :=
  barResolutionMap_f _ _ _ _ _ _ n

/-- On the term of index zero of the augmented bar resolutions, the diagonal bimodule, the map
induced by a homomorphism `g : A → B` of `k`-algebras is `g`. -/
@[simp]
lemma diagonalBarObjMap_zero : diagonalBarObjMap g 0 = diagonalModuleMap g :=
  barResolutionObjMap_zero _ _ _ _ _ _

/-- The maps between the terms of the two-sided bar resolutions commute with the
differentials. -/
@[reassoc]
lemma diagonalBarObjMap_comp_map_barD (n : ℕ) :
    diagonalBarObjMap g (n + 1) ≫
        (restrictScalars.{u, u, u} (Algebra.TensorProduct.map g g).toRingHom).map
          ((extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
            (A := B) (B := B)).toRingHom).barD (diagonalModule k B) n) =
      (extendRestrictScalarsAdj.{u, u, u} (Algebra.TensorProduct.includeRight (R := k)
        (A := A) (B := A)).toRingHom).barD (diagonalModule k A) n ≫ diagonalBarObjMap g n :=
  barResolutionObjMap_comp_map_barD _ _ g.toRingHom (Algebra.TensorProduct.map g g).toRingHom
    (map_comp_includeRight g) (diagonalModuleMap g) n

/-- In degree zero, the morphism of two-sided bar resolutions is `g ⊗ g`. -/
lemma diagonalBarObjMap_barZero (x : A ⊗[k] A) :
    diagonalBarObjMap g 1 (barZero k A x) = barZero k B (Algebra.TensorProduct.map g g x) :=
  (barResolutionObjMap_succ_mk _ _ g.toRingHom (Algebra.TensorProduct.map g g).toRingHom
    (map_comp_includeRight g) (diagonalModuleMap g) 0 x _).trans
      (congrArg (ExtendScalars.mk _ _) ((diagonalModuleMap_apply g _).trans
        (congrArg (diagonalModuleEquiv k B).symm
          ((congrArg g (AddEquiv.apply_symm_apply _ _)).trans (map_one g)))))

/-- In degree one, the morphism of two-sided bar resolutions is `g ⊗ g ⊗ g`. -/
lemma diagonalBarObjMap_barOne (x y : A ⊗[k] A) :
    diagonalBarObjMap g 2 (barOne k A x y) =
      barOne k B (Algebra.TensorProduct.map g g x) (Algebra.TensorProduct.map g g y) :=
  (barResolutionObjMap_succ_mk _ _ g.toRingHom (Algebra.TensorProduct.map g g).toRingHom
    (map_comp_includeRight g) (diagonalModuleMap g) 1 x _).trans
      (congrArg (ExtendScalars.mk _ _) (diagonalBarObjMap_barZero g y))

end DCAG.CompleteIntersection
