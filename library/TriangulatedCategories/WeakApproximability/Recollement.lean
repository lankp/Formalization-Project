/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Triangulated.Functor
public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.Basic

/-!
# Recollements and their two gluing triangles

A recollement `D_Z → D → D_U` of triangulated categories
(`DCAG.WeakApproximability.Recollement`, in
`library/TriangulatedCategories/WeakApproximability/Defs.lean`; [LP26, §2.1.4, Setup 4.1]) consists
of exact functors `i_* : D_Z → D` with adjoints `i^* ⊣ i_* ⊣ i^!` and `j^* : D → D_U` with adjoints
`j_! ⊣ j^* ⊣ j_*`, such that `i_*`, `j_!` and `j_*` are fully faithful and the kernel of `j^*` is
the essential image of `i_*`, with natural distinguished triangles
`j_!j^*X → X → i_*i^*X → j_!j^*X[1]` and `i_*i^!X → X → j_*j^*X → i_*i^!X[1]`.  This file has the
two triangles as objects, and the vanishing of the three composites.

The `CommShift` and `IsTriangulated` data of the six functors are fields (Mathlib derives additivity
from the latter).  The two connecting maps are natural transformations, so that the triangles are
functorial.  The first two maps in each triangle are by definition the unit and the counit of the
adjunctions.

## Main definitions

* `DCAG.WeakApproximability.Recollement.firstTriangle`,
  `DCAG.WeakApproximability.Recollement.secondTriangle`: the two gluing triangles.

## Main results

* `DCAG.WeakApproximability.Recollement.isZero_jStar_iLower`: Objectwise vanishing of
  `j^* i_*`.
* `DCAG.WeakApproximability.Recollement.isZero_iShriek_jUpper`: Objectwise vanishing of
  `i^! j_*`.
* `DCAG.WeakApproximability.Recollement.isZero_iStar_jShriek`: Objectwise vanishing of
  `i^* j_!`.

## References

* [LP26, §2.1.4, Setup 4.1]
-/

@[expose] public section

namespace DCAG.WeakApproximability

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
lemma isZero_jStar_iLower (X : DZ) : IsZero (R.jStar.obj (R.iLower.obj X)) :=
  (Functor.zero_obj X).of_iso (R.iLowerCompJStarIso.app X)

/-- Objectwise vanishing of `i^! j_*`. -/
lemma isZero_iShriek_jUpper (X : DU) : IsZero (R.iShriek.obj (R.jUpper.obj X)) :=
  (Functor.zero_obj X).of_iso (R.jUpperCompIShriekIso.app X)

/-- Objectwise vanishing of `i^* j_!`. -/
lemma isZero_iStar_jShriek (X : DU) : IsZero (R.iStar.obj (R.jShriek.obj X)) :=
  (Functor.zero_obj X).of_iso (R.jShriekCompIStarIso.app X)

end Recollement
end DCAG.WeakApproximability
