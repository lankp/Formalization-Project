/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/UnibranchCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable

/-!
# Points of a representable presheaf with values in fields

## Main results

* `AlgebraicGeometry.Space.class_eq_class_of_schemePoint_eq`: two such points with the same image in
  the scheme give the same point of the presheaf.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Points with values in fields of a representable presheaf with the same image in the scheme give
the same point of the presheaf. -/
theorem class_eq_class_of_schemePoint_eq (U : BigFppfOver B S hS)
    (p q : FieldValuedPoint B S hS (yoneda.obj U))
    (h : schemePoint B S hS U p = schemePoint B S hS U q) :
    p.class B S hS (yoneda.obj U) = q.class B S hS (yoneda.obj U) :=
  injective_pointsToScheme B S hS U h

end AlgebraicGeometry.Space
