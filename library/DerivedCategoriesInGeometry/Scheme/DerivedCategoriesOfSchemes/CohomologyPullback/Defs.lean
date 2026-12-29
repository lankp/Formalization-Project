/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CohomologyPullback.Comparison

/-!
# The cohomology sheaves of a derived pullback

## Main definitions

* `DCAG.Duality.cohomologyPullbackMap`: the canonical map
  $f^*H^m(M) \to H^m(\mathbf{L}f^*M)$ for an object `M` of the derived category.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The canonical map $f^*H^m(M) \to H^m(\mathbf{L}f^*M)$, natural in the object `M` of the derived
category. -/
def cohomologyPullbackMap (m : ℤ) :
    DerivedCategory.homologyFunctor Y.Modules m ⋙ Scheme.Modules.pullback f ⟶
      derivedPullback f ⋙ DerivedCategory.homologyFunctor X.Modules m :=
  (existsUnique_cohomologyPullbackMap f m).choose

end DCAG.Duality
