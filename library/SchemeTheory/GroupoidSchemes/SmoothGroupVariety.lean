/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Preliminaries.Tags.Attribute
public import SchemeTheory.Varieties.Defs.Basic
import SchemeTheory.GroupoidSchemes.OverField.Irreducible
import SchemeTheory.GroupoidSchemes.OverField.Separated
import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres

/-!
# Connected smooth group schemes are varieties

A connected smooth quasi-compact group scheme over a field is a variety.

## Main results

* `AlgebraicGeometry.isVariety_of_smooth_of_grpObj`

## References

* [Stacks Project, Tags 056T, 0B7Q and 047L](https://stacks.math.columbia.edu/tag/0B7Q)

## Tags

group scheme, variety
-/

public section

open CategoryTheory MonoidalCategory

universe u

namespace AlgebraicGeometry

/-- **Notation 5.12 (the group)** (`not:group`).

Source statement: "$G$ is a variety."

A connected smooth quasi-compact group scheme over a field is a variety: it is reduced since it is
smooth, irreducible by `AlgebraicGeometry.irreducibleSpace_of_connectedSpace` and separated by
`AlgebraicGeometry.isSeparated_of_groupScheme_over_field`. -/
@[paper Lan26n "not:group" "(the group)"]
theorem isVariety_of_smooth_of_grpObj {k : Type u} [Field k] (G : Over (Spec (.of k))) [GrpObj G]
    [Smooth G.hom] [QuasiCompact G.hom] [ConnectedSpace G.left] : IsVariety k G.hom := by
  have h1 : IrreducibleSpace G.left := irreducibleSpace_of_connectedSpace G
  have h2 : IsReduced G.left :=
    have := geometricallyReduced_of_smooth G.hom
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian G.hom
  have h3 : G.left.IsSeparated := isSeparated_of_groupScheme_over_field ⟨G⟩
  exact
    { toIsIntegral := isIntegral_of_irreducibleSpace_of_isReduced G.left
      toIsSeparated := .of_comp G.hom (Limits.terminal.from _)
      toLocallyOfFiniteType := inferInstance
      toQuasiCompact := inferInstance }

end AlgebraicGeometry
