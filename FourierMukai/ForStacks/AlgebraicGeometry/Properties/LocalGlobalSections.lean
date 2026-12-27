/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Noetherian
public import StacksFrontier.AlgebraicGeometry.Properties.Normal
import StacksFrontier.AlgebraicGeometry.Properties.NormalConnectedIntegral
import StacksFrontier.AlgebraicGeometry.Surfaces.NegativeCurveAlgebraizationLocalRings

/-!
# Normal schemes whose ring of global functions is local

If the ring of global functions of a scheme is local, then it has no idempotents other than `0` and
`1`, so the scheme is connected.  A connected normal Noetherian scheme is integral.

## Main results

* `AlgebraicGeometry.Scheme.isIntegral_of_isNormal_of_isLocalRing_globalSections`: a normal
  Noetherian scheme with a local ring of global functions is integral.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 033N.

## Tags

normal scheme, integral scheme, connected scheme
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme

/-- A normal Noetherian scheme `X` whose ring of global functions is local is integral: `X` is
connected, because the ring has no idempotents other than `0` and `1`, and a connected normal
Noetherian scheme is integral ([Stacks, Tag 033N]). -/
theorem isIntegral_of_isNormal_of_isLocalRing_globalSections (X : Scheme.{u})
    [IsLocallyNoetherian X] [IsNormal X] [IsLocalRing Γ(X, ⊤)] : IsIntegral X :=
  have : ConnectedSpace X := connectedSpace_of_bijective_appTop (R := Γ(X, ⊤)) (toSpecΓ X) (by
    rw [toSpecΓ_appTop, Iso.inv_hom_id]
    exact Function.bijective_id)
  isIntegral_of_isNormal_of_connectedSpace X

end AlgebraicGeometry.Scheme
