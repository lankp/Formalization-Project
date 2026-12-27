/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Divisor
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.StalkMaps.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Transport

/-!
# The pullback of a rational section along a flat morphism

A flat morphism $p \colon Y \to W$ maps generic points to generic points, and the canonical map
$\omega_{p(\eta)} \to (\mathbf{L}p^*\omega)_\eta$ is injective on cohomology.  Hence a rational
section of $\omega$ has a pullback, a rational section of $\mathbf{L}p^*\omega$.  For an open
immersion it is the restriction.

## Main definitions

* `AlgebraicGeometry.RationalSection.pullback`

## Main results

* `AlgebraicGeometry.RationalSection.divisor_pullback_apply`: the canonical divisor of the pullback,
  at the points at which `p` induces an isomorphism of the local rings.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

@[expose] public noncomputable section

open CategoryTheory
open Stacks.Duality Stacks.ModuleSkyscraper AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry.RationalSection

variable {W Y : Scheme.{u}} {ω : quasiCoherentDerivedCategory W}

/-- The pullback of a rational section along a flat morphism `p`: at a generic point $\eta$ of the
source it is the image of the value at $p(\eta)$ in the stalk of $H^m(\mathbf{L}p^*\omega)$.  For
the inclusion of an open subscheme it is the restriction. -/
def pullback (p : Y ⟶ W) [Flat p] (s : RationalSection ω.obj) :
    RationalSection ((pullbackQCoh p).obj ω).obj where
  degree η := s.degree ⟨p η.1, mem_genericPoints_of_flat p η.2⟩
  val η := pullbackStalkMap p ω η.1 _ (s.val ⟨p η.1, mem_genericPoints_of_flat p η.2⟩)
  ne_zero η h0 := s.ne_zero _ (pullbackStalkMap_injective p ω _
    (Flat.stalkMap p η.1) (h0.trans (map_zero (pullbackStalkMap p ω η.1
      (s.degree ⟨p η.1, mem_genericPoints_of_flat p η.2⟩)).hom).symm))

variable [IsNormal W] [IsLocallyNoetherian W] [IsNormal Y] [IsLocallyNoetherian Y]

/-- The canonical divisor of the pullback of `s` has at `y` the coefficient of the canonical divisor
of `s` at `p y`, if `p` induces an isomorphism of the local rings at `y`. -/
theorem divisor_pullback_apply (p : Y ⟶ W) [Flat p] (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ((pullbackQCoh p).obj ω).obj) (s : RationalSection ω.obj) (y : Y)
    [IsIso (p.stalkMap y)] : (s.pullback p).divisor hω' y = s.divisor hω (p y) := by
  let m := s.degree ⟨p _, mem_genericPoints_of_flat p (Y.componentGenericPoint y).2⟩
  have := isIso_pullbackStalkMap p ω y m
  exact divisor_apply_eq_divisor_apply p hω hω' s _ (fun _ h ↦ mem_genericPoints_of_flat p h)
    (Y.componentGenericPoint_specializes y) rfl (pullbackStalkMap p ω y m)
      (pullbackStalkMap p ω _ _)
        (ConcreteCategory.bijective_of_isIso (pullbackStalkMap p ω y m)).surjective
        (specializationMap_pullbackStalkMap p _) rfl

end AlgebraicGeometry.RationalSection
