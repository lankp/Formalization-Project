/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.StalkMaps.Basic
public import StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.FlatCodimensionZero

/-!
# The pullback of a rational section along a flat morphism

A flat morphism $p \colon Y \to W$ maps generic points to generic points, and the canonical map
$\omega_{p(\eta)} \to (\mathbf{L}p^*\omega)_\eta$ is injective on cohomology.  Hence a rational
section of $\omega$ has a pullback, a rational section of $\mathbf{L}p^*\omega$.  For an open
immersion it is the restriction.

## Main definitions

* `AlgebraicGeometry.RationalSection.pullback`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
-/

@[expose] public noncomputable section

open CategoryTheory
open Stacks.Duality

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

end AlgebraicGeometry.RationalSection
