/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactMonomorphicFieldRepresentative.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers

/-!
# Points with a quasi-compact monomorphic field-valued representative

## Main definitions

* `AlgebraicGeometry.Space.HasQuasiCompactMonomorphicFieldRepresentative`: a point is represented by
  a quasi-compact monomorphism `Spec k ⟶ F` with `k` a field

## References

* [Stacks Project, Tag 03JV](https://stacks.math.columbia.edu/tag/03JV)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Some field-valued representative `Spec k ⟶ F` of `x` is a quasi-compact monomorphism
([Stacks, Tag 03JV (4)]). -/
@[stacks 03JV "part (4)"]
def HasQuasiCompactMonomorphicFieldRepresentative (x : points B S hS F) : Prop :=
  ∃ p : FieldValuedPoint B S hS F,
    p.class B S hS F = x ∧
    Mono (fieldMorphism B S hS F p) ∧
    IsQuasiCompact B S hS (fieldMorphism B S hS F p)

/-- A point represented by a quasi-compact monomorphism `Spec k ⟶ F` is represented by a
monomorphism. -/
theorem HasQuasiCompactMonomorphicFieldRepresentative.hasMonomorphicFieldRepresentative
    {x : points B S hS F}
    (h : HasQuasiCompactMonomorphicFieldRepresentative B S hS F x) :
    HasMonomorphicFieldRepresentative B S hS F x := by
  obtain ⟨p, hpx, hmono, -⟩ := h
  exact ⟨p, hpx, hmono⟩

end AlgebraicGeometry.Space

end
