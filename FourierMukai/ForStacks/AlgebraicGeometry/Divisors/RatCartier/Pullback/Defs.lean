/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.LocalEquation

/-!
# The pullback of a `ℚ`-Cartier divisor

Let `D` be a `ℚ`-Cartier divisor on a normal scheme `W`.  Its pullback along a morphism `h : Y ⟶ W`
of normal schemes, which maps generic points to generic points, is
$\frac{1}{n}\operatorname{div}(h^*\psi)$ over an open subset on which
$nD = \operatorname{div}(\psi)$.

## Main definitions

* `AlgebraicGeometry.ratCartierPullback`: the pullback $h^*D$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 (2).
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] [IsNormal Y]
  [IsLocallyNoetherian Y] (h : Y ⟶ W) (hh : Set.MapsTo h (genericPoints Y) (genericPoints W))

/-- The pullback $h^*D$ of a `ℚ`-Cartier divisor along a morphism of normal schemes which maps
generic points to generic points ([Lan26m, Definition 9.2 (2)]).  Its defining property is
`AlgebraicGeometry.isLocalEquation_ratCartierPullback`. -/
noncomputable def ratCartierPullback {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D) :
    AlgebraicCycle Y ℚ :=
  (existsUnique_ratCartierPullback h hh hD).choose

end AlgebraicGeometry
