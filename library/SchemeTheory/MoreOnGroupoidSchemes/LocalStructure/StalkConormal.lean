/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Groupoids/More/LocalStructure/StalkConormal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Scheme

/-!
# The homomorphism of local rings at a point with given image

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.stalkMapAt`: the homomorphism `𝒪_{Y, y} ⟶ 𝒪_{X, x}` of a morphism
  `f` with `f(x) = y`. -/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Hom

/-- The homomorphism `𝒪_{Y, y} ⟶ 𝒪_{X, x}` of a morphism `f` with `f(x) = y`. -/
noncomputable def stalkMapAt {X Y : Scheme.{u}} (f : X ⟶ Y) (x : X) (y : Y) (h : f x = y) :
    Y.presheaf.stalk y →+* X.presheaf.stalk x :=
  (eqToHom (congrArg Y.presheaf.stalk h.symm) ≫ f.stalkMap x).hom

/-- The homomorphism of local rings of a composition. -/
private theorem comp_stalkMap_hom {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) :
    (f.stalkMap x).hom.comp (g.stalkMap (f x)).hom = ((f ≫ g).stalkMap x).hom :=
  (congrArg CommRingCat.Hom.hom (Scheme.Hom.stalkMap_comp f g x)).symm

/-- `stalkMapAt` of a composition. -/
theorem stalkMapAt_comp {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) (y : Y) (z : Z)
    (hf : f x = y) (hg : g y = z) :
    (f.stalkMapAt x y hf).comp (g.stalkMapAt y z hg) =
      (f ≫ g).stalkMapAt x z (by rw [Scheme.Hom.comp_apply, hf, hg]) := by
  subst y z
  exact comp_stalkMap_hom f g x

/-- `stalkMapAt` of equal morphisms. -/
theorem stalkMapAt_congr {X Y : Scheme.{u}} (f g : X ⟶ Y) (e : f = g) (x : X) (y : Y)
    (hf : f x = y) (hg : g x = y) : f.stalkMapAt x y hf = g.stalkMapAt x y hg := by
  subst g
  obtain rfl : hf = hg := Subsingleton.elim _ _
  rfl

end AlgebraicGeometry.Scheme.Hom
