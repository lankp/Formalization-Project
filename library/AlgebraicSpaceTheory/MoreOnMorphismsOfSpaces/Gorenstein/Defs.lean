/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import Preliminaries.MoreOnAlgebra.Etale.PermanenceOfProperties
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.Morphism

/-!
# Gorenstein morphisms of algebraic spaces

A Gorenstein morphism of algebraic spaces is `AlgebraicGeometry.Space.IsGorenstein`
([Stacks, Tag 0E14]), here for a morphism of the category of algebraic spaces.  It occurs in the
results of [GL26] stated in `preprints/`.

## Main definitions

* `DCAG.AlgebraicSpace.Elliptic.IsGorensteinHom`: Gorenstein morphisms.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Reminder 11.2.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.AlgebraicSpace.Elliptic

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Gorenstein morphism** of algebraic spaces (Stacks 0E14): AxiomMath's `Space.IsGorenstein`,
flat at every point of the source with Gorenstein fibre local rings in every pointed étale
chart.  An abbreviation: it writes AxiomMath's property for the morphism `f` of spaces instead of
that of sheaves. -/
abbrev IsGorensteinHom {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) : Prop :=
  Space.IsGorenstein B S hS f.hom

end DCAG.AlgebraicSpace.Elliptic
