/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.Basic
public import Mathlib.CategoryTheory.Triangulated.Functor
public import FourierMukai.Tags.Attribute

/-!
# Recollements and their two gluing triangles

This file defines recollements of triangulated categories, following §2.1.4 and
Setup 4.1 of Lank--Pauwels, *Gluing weak approximability along recollements*.

The six functors are exact: their `CommShift` and `IsTriangulated` data are fields (Mathlib derives
additivity from the latter).  The kernel condition is written with chosen isomorphisms, as in
[LP26].  The two connecting maps are natural transformations, which packages the functoriality in
Setup 4.1.  The first two maps in each gluing triangle are definitionally the relevant adjoint
(co)unit, rather than arbitrary maps later assumed to be equal to them.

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

## References

* [LP26, §2.1.4, Setup 4.1]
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
