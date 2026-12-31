/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianVariety.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Abelian varieties

An abelian variety over a field `k` is a group scheme over `k` whose underlying scheme is a
proper, geometrically integral variety over `k`.

## Main definitions

* `DCAG.Groupoids.abelianVarietyDimension` is the dimension of an abelian variety, as a
  natural number.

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
