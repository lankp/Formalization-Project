/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/LocalStructure/StalkConormal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.RingTheory.Ideal.Cotangent

/-!
# Stalk maps at a prescribed image point, and the conormal module of a morphism at a point

Mathlib's `AlgebraicGeometry.Scheme.Hom.stalkMap` of `f : X ⟶ Y` at `x : X` goes out of the
stalk of `Y` at the point `f x`.  When a morphism is known to send `x` to a particular point
`y`, writing `f x` everywhere forces a transport along `f x = y` at every composition.  This
file records the variant `AlgebraicGeometry.Scheme.Hom.stalkMapAt` that takes the target point
as an argument together with the proof that it is the image of `x`, and shows that it
composes.

It also records the *conormal ideal* of a morphism at a point of its source, the kernel of
the stalk map, together with the map of conormal modules `I/I² → I'/I'²` attached to a
commuting triangle.  For a section `e : X ⟶ Y` of a morphism `Y ⟶ X`, the conormal ideal at
`x` is the ideal `I` whose quotient `I/I²` is the conormal module of `e` at `x`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.stalkMapAt`: the stalk map of `f` at `x`, out of the stalk at
  a prescribed image point `y` of `x`.

## Main results

* `AlgebraicGeometry.Scheme.Hom.stalkMapAt_comp`: `stalkMapAt` turns a composite of morphisms
  into a composite of ring maps.

## Implementation notes

The conormal map is `Ideal.mapCotangent` for the `ℤ`-algebra map underlying `stalkMapAt`, so
it is `ℤ`-linear; an equality of such maps is exactly an equality of the underlying functions
on `I/I²`, which is what the statements about a groupoid scheme at an identity need.
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The stalk map of `f : X ⟶ Y` at `x : X`, written out of the stalk of `Y` at a point `y`
given together with a proof that `f x = y`. -/
noncomputable def stalkMapAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    Y.presheaf.stalk y →+* X.presheaf.stalk x :=
  (eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap x).hom

/-- The underlying ring maps of the stalk maps of `f` and `g` compose to that of `f ≫ g`. -/
private theorem comp_stalkMap_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f.stalkMap x).hom.comp (g.stalkMap (f x)).hom = ((f ≫ g).stalkMap x).hom := by
  rw [Scheme.Hom.stalkMap_comp]
  rfl

/-- The stalk maps at prescribed image points compose. -/
theorem stalkMapAt_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (y : Y) (z : Z)
    (hf : f x = y) (hg : g y = z) :
    (f.stalkMapAt x y hf).comp (g.stalkMapAt y z hg) =
      (f ≫ g).stalkMapAt x z (by rw [Scheme.Hom.comp_apply, hf, hg]) := by
  subst y z
  exact comp_stalkMap_hom f g x

/-- Equal morphisms have equal stalk maps at a prescribed image point. -/
theorem stalkMapAt_congr {X Y : Scheme.{u}} (f g : X ⟶ Y) (e : f = g) (x : X) (y : Y)
    (hf : f x = y) (hg : g x = y) : f.stalkMapAt x y hf = g.stalkMapAt x y hg := by
  subst g
  obtain rfl : hf = hg := Subsingleton.elim _ _
  rfl

end AlgebraicGeometry.Scheme.Hom

end
