/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianVariety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Geometrically.Integral
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.Topology.KrullDimension
public import SchemeTheory.Varieties.Defs.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Abelian varieties

An abelian variety over a field `k` is a group scheme over `k` whose underlying scheme is a
proper, geometrically integral variety over `k`.

## Main definitions

* `DCAG.Groupoids.abelianVarietyDimension` is the dimension of an abelian variety, as a
  natural number.

## Implementation notes

A group scheme over `k` is a group object `A` in schemes over `Spec k`. Both conditions are
stated for its structure morphism `A.hom`, as `AlgebraicGeometry.IsProperVariety` and
`AlgebraicGeometry.GeometricallyIntegral`, and the class extends both.

Scheme dimension is valued in `WithBot ℕ∞`; `abelianVarietyDimension` reads it as a natural
number by `unbotD 0` followed by `ENat.toNat`. For an abelian variety the scheme is nonempty and
its dimension finite, so this loses nothing.

## References

* [Stacks Project, Tag 03RO](https://stacks.math.columbia.edu/tag/03RO)
* [Stacks Project, Tag 04L1](https://stacks.math.columbia.edu/tag/04L1)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Groupoids

/-- The dimension of an abelian variety, as a natural number. -/
@[sga "7 IX 2.1.5" "α = dim B_o in (2.1.9)"]
noncomputable abbrev abelianVarietyDimension {k : Type u} [Field k]
    (A : Over (Spec (.of k))) : ℕ :=
  (topologicalKrullDim A.left).unbotD 0 |>.toNat

end DCAG.Groupoids

end
