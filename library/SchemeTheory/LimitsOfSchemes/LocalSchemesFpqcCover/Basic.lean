/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LocalSchemesFpqcCover/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.RingTheory.Flat.Localization
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Pullback.StalkFromSpecStalk
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Pi.Basic
public import Mathlib.Topology.JacobsonSpace
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import SchemeTheory.MorphismsOfSchemes.FinitePresentationPoint

/-!
# The complement of finitely many closed points together with their local schemes is an fpqc cover

Let `S` be a scheme and let `s : I → S` be a finite family of closed points.  Write
`U = S \ {s i | i}` for the open complement and `S_i = Spec 𝒪_{S, s i}` for the local scheme at
`s i`.  This file shows that the family consisting of the open immersion `U ⟶ S` and the
canonical morphisms `S_i ⟶ S` is a covering family for the fpqc topology, provided `U ⟶ S` is
quasi-compact.

## Main results

* `AlgebraicGeometry.instFlatFromSpecStalk`: the canonical morphism `Spec 𝒪_{S, x} ⟶ S` is flat,
  as an instance.

## Implementation notes

The index type of the family is `Option I`, with `none` naming the open complement and `some i`
naming the local scheme at `s i`.

Quasi-compactness of the covering family is *not* quasi-compactness of each of its members: the
morphism `Spec 𝒪_{S, x} ⟶ S` need not be quasi-compact when `S` is not quasi-separated, since the
preimage of an affine open need not be a quasi-compact open of the spectrum of the local ring.
The condition that the fpqc topology actually asks for is the weaker one of
`AlgebraicGeometry.QuasiCompactCover`: every affine open of `S` is a finite union of images of
quasi-compact opens of the members.  That holds here, and the proof uses the whole of each `S_i`,
which is quasi-compact because it is affine.

The key point for the local members is that if an open `V` contains `s i` then it contains every
point specializing to `s i`, so the image of the whole of `S_i` is already inside `V`.  The same
observation, applied to the closed points themselves, is what makes the overlap of two distinct
local schemes land in the open complement: a point specializing to both `s i` and `s j` cannot be
any of the closed points of the family unless `i = j`.

## References

* [Stacks Project, Tag 0E8Q](https://stacks.math.columbia.edu/tag/0E8Q)
* [Stacks Project, Tag 022B](https://stacks.math.columbia.edu/tag/022B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Topology TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The canonical morphism `Spec 𝒪_{X, x} ⟶ X` is flat, available to instance search. -/
instance instFlatFromSpecStalk (X : Scheme.{u}) (x : X) : Flat (X.fromSpecStalk x) :=
  flat_fromSpecStalk X x

end AlgebraicGeometry

end
