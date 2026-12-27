/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Etale.NormalCrossings.Defs

/-!
# Strict normal crossings support

## Main definitions

* `AlgebraicGeometry.HasStrictNormalCrossingsSupport`: the reduced closed subscheme on a closed
  subset is a strict normal crossings divisor.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.3.
* [Stacks Project, Tag 0BI9](https://stacks.math.columbia.edu/tag/0BI9)
-/

@[expose] public section

open TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **Definition 9.3** (`def:vanishing-snc`): a closed subset has strict normal crossings support if
the reduced closed subscheme on it is a strict normal crossings divisor.

Source statement: "Let $Y$ be a regular Noetherian scheme.  A $\mathbb{Q}$-divisor on $Y$, or a
closed subset of $Y$ of pure codimension one, has strict normal crossings support if the reduced
divisor with the same support is a strict normal crossings divisor."

Strict normal crossings divisors are those of [Stacks, Tag 0BI9], AxiomMath's
`Stacks.Divisors.IsStrictNormalCrossingsDivisor`.  A closed subset with this property has pure
codimension one or is empty, since the reduced subscheme is an effective Cartier divisor.  A
`ℚ`-divisor `D` has strict normal crossings support if its support
`AlgebraicGeometry.AlgebraicCycle.closedSupport D` has. -/
@[paper Lan26m "def:vanishing-snc"]
def HasStrictNormalCrossingsSupport {Y : Scheme.{u}} [IsLocallyNoetherian Y] (Z : Closeds Y) :
    Prop :=
  Stacks.Divisors.IsStrictNormalCrossingsDivisor (Scheme.IdealSheafData.vanishingIdeal Z)

end AlgebraicGeometry
