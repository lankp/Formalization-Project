/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.RingTheory.RegularRing.Localization
public import StacksFrontier.AlgebraicGeometry.Scheme.Points.StalkSpecialization

/-!
# Regularity of local rings at generalizations

The local ring of a scheme at a generalization of a point with regular local ring is regular.

## Main results

* `AlgebraicGeometry.Scheme.isRegularLocalRing_stalk_of_specializes`: regularity of local rings
  passes to generalizations.

## References

* [Stacks Project, Tag 0AFS](https://stacks.math.columbia.edu/tag/0AFS)
-/

public section

universe u

namespace AlgebraicGeometry.Scheme

/-- **Regularity of local rings passes to generalizations.**  If `y ⤳ x` and the local ring of
`X` at `x` is regular, so is its local ring at `y`: it is a localization of the former at a prime
(AxiomMath's `Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes`), and
localizations of regular local rings are regular (Stacks 0AFS). -/
theorem isRegularLocalRing_stalk_of_specializes {X : Scheme.{u}} {x y : X} (h : y ⤳ x)
    [IsRegularLocalRing (X.presheaf.stalk x)] : IsRegularLocalRing (X.presheaf.stalk y) := by
  let : Algebra (X.presheaf.stalk x) (X.presheaf.stalk y) :=
    (X.presheaf.stalkSpecializes h).hom.toAlgebra
  have := Stacks.StalkSpecialization.isLocalization_atPrime_stalkSpecializes h
  exact IsLocalization.AtPrime.isRegularLocalRing
    ((IsLocalRing.maximalIdeal (X.presheaf.stalk y)).under (X.presheaf.stalk x))

end AlgebraicGeometry.Scheme
