/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.TorIndependence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs

/-!
# Tor-independent squares and the faces of the base-change cube

The vocabulary on base change of the results of [GL26] stated in `preprints/`: tor-independent
squares of algebraic spaces, and the six faces of the cube obtained from a fibre product by base
change.  It holds definitions only; their API is in
`library/TopicsForDerivedCategoriesInGeometry/BaseChange/BoundedCoherent/TorIndependent.lean` and
`library/TopicsForDerivedCategoriesInGeometry/FourierMukaiTheory/Openness/Locus/ResidueCube.lean`,
which import this file.

## Main definitions

* `DCAG.BaseChange.IsTorIndependentSquare`: tor-independent squares.
* `DCAG.BaseChange.CubeFacesTorIndependent`: the six faces of the base-change cube are
  tor-independent squares.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
* [Stacks, Tag 08IP]
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.BaseChange

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A **tor-independent square** of algebraic spaces (Stacks 08IP, 08IR; GL26 §2, §6): a
cartesian square
```
P --snd--> Y
|fst       |b
X ---a---> Z
```
in `AlgebraicSpaces B S hS` whose legs `a`, `b` are Tor independent (AxiomMath's
`TorIndependent`, Stacks 08IP). -/
structure IsTorIndependentSquare {P X Y Z : AlgebraicSpaces B S hS} (fst : P ⟶ X) (snd : P ⟶ Y)
    (a : X ⟶ Z) (b : Y ⟶ Z) : Prop where
  /-- The square is cartesian. -/
  isPullback : IsPullback fst snd a b
  /-- The legs into the corner are Tor independent (Stacks 08IP). -/
  torIndependent : TorIndependent X.2 Y.2 Z.2 a.hom b.hom

end DCAG.BaseChange

namespace DCAG.BaseChange

open DCAG.IntegralTransform

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ T : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')

/-- The six faces of the cube obtained by base change along `t : T ⟶ S'` are tor-independent
squares.  With `g_i = pullback.snd f_i t`, `t_i = pullback.fst f_i t` and `t' = cubeMap f₁ f₂ t`,
the faces are, in this order: `Y₁ ×_S Y₂` over `f₁`, `f₂`; the top face over `g₁`, `g₂`; `Y₁ ×_S T`
over `f₁`, `t`; `Y₂ ×_S T` over `f₂`, `t`; the face over `Y₁` through `t'`; the face over `Y₂`
through `t'`. -/
abbrev CubeFacesTorIndependent (t : T ⟶ S') : Prop :=
  IsTorIndependentSquare (pullback.fst f₁ f₂) (pullback.snd f₁ f₂) f₁ f₂ ∧
    IsTorIndependentSquare (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t))
      (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ t)
      (pullback.snd f₂ t) ∧
    IsTorIndependentSquare (pullback.fst f₁ t) (pullback.snd f₁ t) f₁ t ∧
    IsTorIndependentSquare (pullback.fst f₂ t) (pullback.snd f₂ t) f₂ t ∧
    IsTorIndependentSquare (cubeMap f₁ f₂ t)
      (pullback.fst (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.fst f₁ f₂)
      (pullback.fst f₁ t) ∧
    IsTorIndependentSquare (cubeMap f₁ f₂ t)
      (pullback.snd (pullback.snd f₁ t) (pullback.snd f₂ t)) (pullback.snd f₁ f₂)
      (pullback.fst f₂ t)

end DCAG.BaseChange
