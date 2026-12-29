/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/NeighborhoodsStalksPoints/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.EtalePoint
public import Preliminaries.Tags.StacksAttribute

/-!
# Geometric points and their étale neighborhoods

A geometric point of a scheme is a morphism from the spectrum of an algebraically closed field. We
also define when it lies over an ordinary point, its étale neighborhoods, and the morphisms between
such neighborhoods.

## Main definitions

* `AlgebraicGeometry.GeometricPoint` is a geometric point of a scheme.
* `AlgebraicGeometry.GeometricPoint.LiesOver` says that a geometric point has a given image in the
  underlying space.

## Implementation notes

A geometric point records its chosen algebraically closed field. A morphism of étale neighborhoods
records both the map over the base and its compatibility with the chosen lifts of the geometric
point. Étale neighborhoods of a geometric point live in the namespace `GeometricPoint`, apart from
the étale neighborhoods of an ordinary point of a scheme.

## References

* [Stacks Project, Tag 03PO](https://stacks.math.columbia.edu/tag/03PO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace AlgebraicGeometry

/-- A geometric point of a scheme is a morphism from the spectrum of an algebraically closed field.
-/
@[stacks 03PO "part (1)", sga "4½ Arcata 2.3.1" "special case", sga "7 XIX 1.4"]
structure GeometricPoint (S : Scheme.{u}) where
  /-- The algebraically closed residue field of the geometric point. -/
  residueField : Type u
  [field_residueField : Field residueField]
  [isAlgClosed_residueField : IsAlgClosed residueField]
  /-- The morphism from the spectrum of the residue field to the scheme. -/
  hom : Spec (.of residueField) ⟶ S

namespace GeometricPoint

attribute [instance] field_residueField isAlgClosed_residueField

/-- The spectrum which is the source of a geometric point. -/
abbrev source {S : Scheme.{u}} (s : GeometricPoint S) : Scheme.{u} :=
  Spec (.of s.residueField)

/-- A geometric point lies over the point which is its image in the underlying topological space.
-/
@[stacks 03PO "part (2)"]
abbrev LiesOver {S : Scheme.{u}} (s : GeometricPoint S) (x : S) : Prop := s.hom default = x

end GeometricPoint

end AlgebraicGeometry

end
