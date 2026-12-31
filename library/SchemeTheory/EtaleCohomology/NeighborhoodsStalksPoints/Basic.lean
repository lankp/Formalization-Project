/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/NeighborhoodsStalksPoints/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Geometric points

## Main definitions

* `AlgebraicGeometry.GeometricPoint`: a morphism from the spectrum of an algebraically closed field.
* `AlgebraicGeometry.GeometricPoint.LiesOver`: a geometric point lies over its image.

## References

* [Stacks Project, Tag 03PO](https://stacks.math.columbia.edu/tag/03PO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A geometric point of a scheme `S` is a morphism `Spec k ⟶ S` for an algebraically closed field
`k`. -/
@[stacks 03PO "part (1)", sga "7 XIX 1.4"]
structure GeometricPoint (S : Scheme.{u}) where
  /-- The algebraically closed residue field of the geometric point. -/
  residueField : Type u
  [field_residueField : Field residueField]
  [isAlgClosed_residueField : IsAlgClosed residueField]
  /-- The morphism from the spectrum of the residue field to the scheme. -/
  hom : Spec (.of residueField) ⟶ S

namespace GeometricPoint

attribute [instance] field_residueField isAlgClosed_residueField

/-- The spectrum of the field of a geometric point. -/
abbrev source {S : Scheme.{u}} (s : GeometricPoint S) : Scheme.{u} :=
  Spec (.of s.residueField)

/-- A geometric point lies over `x` if `x` is its image. -/
@[stacks 03PO "part (2)"]
abbrev LiesOver {S : Scheme.{u}} (s : GeometricPoint S) (x : S) : Prop := s.hom default = x

end GeometricPoint

end AlgebraicGeometry
