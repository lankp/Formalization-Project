/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs

/-!
# The base scheme as an algebraic space

The base scheme `S`, as an object of the big fppf site over `S` and as an algebraic space over `S`.

## Main definitions

* `AlgebraicSpace.baseObject`: the base scheme `S` as an object of the big fppf site over itself:
  the terminal object `Over.mk (𝟙 _)`.
* `AlgebraicSpace.baseSpace`: the base scheme `S` as an algebraic space over itself: the
  representable presheaf of the identity of `S` in `(Sch/S)_fppf` (AxiomMath's `yonedaSpace`, Stacks
  025Z).

## References

* [Stacks Project](https://stacks.math.columbia.edu)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

/-- The base scheme `S` as an object of the big fppf site over itself: the terminal object
`Over.mk (𝟙 _)`.  An abbreviation, so that the lemmas on that terminal object apply to it. -/
abbrev baseObject (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    BigFppfOver B S hS :=
  Over.mk (𝟙 (B.obj hS))

/-- The base scheme `S` as an algebraic space over itself: the representable presheaf of the
identity of `S` in `(Sch/S)_fppf` (AxiomMath's `yonedaSpace`, Stacks 025Z). -/
abbrev baseSpace (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) :
    AlgebraicSpaces B S hS :=
  yonedaSpace B S hS (baseObject B S hS)

end DCAG.AlgebraicSpace
