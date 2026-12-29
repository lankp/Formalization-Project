/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Divisor
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Pullback.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Transport

/-!
# The canonical divisor of the pullback of a rational section

Let `p` be a flat morphism.  The canonical divisor of the pullback of a rational section along `p`
is computed at the points at which `p` induces an isomorphism of the local rings.

## Main results

* `AlgebraicGeometry.RationalSection.divisor_pullback_apply`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

public section

open CategoryTheory
open DCAG.Duality DCAG.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry.RationalSection

variable {W Y : Scheme.{u}} [IsNormal W] [IsLocallyNoetherian W] [IsNormal Y]
  [IsLocallyNoetherian Y] {ω : quasiCoherentDerivedCategory W}

/-- The canonical divisor of the pullback of `s` has at `y` the coefficient of the canonical divisor
of `s` at `p y`, if `p` induces an isomorphism of the local rings at `y`. -/
theorem divisor_pullback_apply (p : Y ⟶ W) [Flat p] (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) (s : RationalSection ω.obj) (y : Y)
    [IsIso (p.stalkMap y)] : (s.pullback p).divisor hω' y = s.divisor hω (p y) := by
  let m := s.degree ⟨p _, mem_genericPoints_of_flat p (Y.componentGenericPoint y).2⟩
  have := isIso_pullbackStalkMap p ω y m
  exact divisor_apply_eq_divisor_apply p hω hω' s _ (isMaximallyDominating_of_flat p)
    (Y.componentGenericPoint_specializes y) rfl (pullbackStalkMap p ω y m)
      (pullbackStalkMap p ω _ _)
        (ConcreteCategory.bijective_of_isIso (pullbackStalkMap p ω y m)).surjective
        (specializationMap_pullbackStalkMap p _) rfl

end AlgebraicGeometry.RationalSection
