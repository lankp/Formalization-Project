/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.WeakApproximability.Basic
import Mathlib.CategoryTheory.Triangulated.Functor
import FourierMukai.Tags.Attribute

/-!
# Recollements and their two gluing triangles

This file defines recollements of triangulated categories, following §2.1.4 and
Setup 4.1 of Lank--Pauwels, *Gluing weak approximability along recollements*.

The six functors are exact: their `CommShift` and `IsTriangulated` data are fields (Mathlib derives
additivity from the latter).  The kernel condition is written with chosen isomorphisms, as in
[LP26].  The two connecting maps are natural transformations, which packages the functoriality in
Setup 4.1.  The first two maps in each gluing triangle are definitionally the relevant adjoint
(co)unit, rather than arbitrary maps later assumed to be equal to them.  No gluing theorem is proved
here.

## Main definitions

The definitions of this subject that the statements of [LP26] use are in
`FourierMukai/WeakApproximability/Defs.lean`.

## Main results

* `FourierMukai.WeakApproximability.Recollement.jStar_iLower_isZero`: Objectwise vanishing of
  `j^* i_*`.
* `FourierMukai.WeakApproximability.Recollement.iShriek_jUpper_isZero`: Objectwise vanishing of
  `i^! j_*`.
* `FourierMukai.WeakApproximability.Recollement.iStar_jShriek_isZero`: Objectwise vanishing of
  `i^* j_!`.
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Pretriangulated CategoryTheory.Triangulated
open ZeroObject

universe vZ uZ vD uD vU uU

namespace Recollement

variable {DZ : Type uZ} {D : Type uD} {DU : Type uU}
  [Category.{vZ} DZ] [Category.{vD} D] [Category.{vU} DU]
  [Preadditive DZ] [Preadditive D] [Preadditive DU]
  [HasZeroObject DZ] [HasZeroObject D] [HasZeroObject DU]
  [HasShift DZ ℤ] [HasShift D ℤ] [HasShift DU ℤ]
  [∀ (n : ℤ), (shiftFunctor DZ n).Additive]
  [∀ (n : ℤ), (shiftFunctor D n).Additive]
  [∀ (n : ℤ), (shiftFunctor DU n).Additive]
  [Pretriangulated DZ] [Pretriangulated D] [Pretriangulated DU]
  [CategoryTheory.IsTriangulated DZ] [CategoryTheory.IsTriangulated D]
  [CategoryTheory.IsTriangulated DU]

variable (R : Recollement DZ D DU)

/-- The first gluing triangle `j_!j^*X → X → i_*i^*X → j_!j^*X[1]`. -/
def firstTriangle (X : D) : Triangle D :=
  Triangle.mk (R.jShriekAdj.counit.app X) (R.iStarAdj.unit.app X)
    (R.firstConnecting.app X)

/-- The second gluing triangle `i_*i^!X → X → j_*j^*X → i_*i^!X[1]`. -/
def secondTriangle (X : D) : Triangle D :=
  Triangle.mk (R.iLowerAdj.counit.app X) (R.jStarAdj.unit.app X)
    (R.secondConnecting.app X)

/-- Naturality of the first gluing triangle. -/
def firstTriangleMap {X Y : D} (f : X ⟶ Y) :
    R.firstTriangle X ⟶ R.firstTriangle Y where
  hom₁ := R.jShriek.map (R.jStar.map f)
  hom₂ := f
  hom₃ := R.iLower.map (R.iStar.map f)
  comm₁ := by
    dsimp [firstTriangle]
    exact (R.jShriekAdj.counit.naturality f).symm
  comm₂ := by
    dsimp [firstTriangle]
    exact (R.iStarAdj.unit.naturality f).symm
  comm₃ := by
    dsimp [firstTriangle]
    exact (R.firstConnecting.naturality f).symm

/-- Naturality of the second gluing triangle. -/
def secondTriangleMap {X Y : D} (f : X ⟶ Y) :
    R.secondTriangle X ⟶ R.secondTriangle Y where
  hom₁ := R.iLower.map (R.iShriek.map f)
  hom₂ := f
  hom₃ := R.jUpper.map (R.jStar.map f)
  comm₁ := by
    dsimp [secondTriangle]
    exact (R.iLowerAdj.counit.naturality f).symm
  comm₂ := by
    dsimp [secondTriangle]
    exact (R.jStarAdj.unit.naturality f).symm
  comm₃ := by
    dsimp [secondTriangle]
    exact (R.secondConnecting.naturality f).symm

/-- The first gluing triangle as a functor `D ⥤ Triangle D`. -/
def firstTriangleFunctor : D ⥤ Triangle D where
  obj := R.firstTriangle
  map := R.firstTriangleMap
  map_id X := by
    ext <;> simp [firstTriangleMap] <;> rfl
  map_comp f g := by
    ext <;> simp [firstTriangleMap] <;> rfl

/-- The second gluing triangle as a functor `D ⥤ Triangle D`. -/
def secondTriangleFunctor : D ⥤ Triangle D where
  obj := R.secondTriangle
  map := R.secondTriangleMap
  map_id X := by
    ext <;> simp [secondTriangleMap] <;> rfl
  map_comp f g := by
    ext <;> simp [secondTriangleMap] <;> rfl

@[simp] lemma firstTriangleFunctor_obj (X : D) :
    R.firstTriangleFunctor.obj X = R.firstTriangle X := rfl

@[simp] lemma secondTriangleFunctor_obj (X : D) :
    R.secondTriangleFunctor.obj X = R.secondTriangle X := rfl

/-- Objectwise vanishing of `j^* i_*`. -/
lemma jStar_iLower_isZero (X : DZ) : IsZero (R.jStar.obj (R.iLower.obj X)) :=
  (Functor.zero_obj X).of_iso (R.iLowerCompJStarIso.app X)

/-- Objectwise vanishing of `i^! j_*`. -/
lemma iShriek_jUpper_isZero (X : DU) : IsZero (R.iShriek.obj (R.jUpper.obj X)) :=
  (Functor.zero_obj X).of_iso (R.jUpperCompIShriekIso.app X)

/-- Objectwise vanishing of `i^* j_!`. -/
lemma iStar_jShriek_isZero (X : DU) : IsZero (R.iStar.obj (R.jShriek.obj X)) :=
  (Functor.zero_obj X).of_iso (R.jShriekCompIStarIso.app X)

end Recollement
end FourierMukai.WeakApproximability
