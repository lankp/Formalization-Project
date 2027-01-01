/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/LocalizedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Over

/-!
# Points of a localized site

Let `Φ` be a point of a site `C` with fibre functor `u`, and `x` in `u(U)`. The point `Φ.over x`
of `C/U` has as fibre at `φ : V ⟶ U` the set of the `y` in `u(V)` with `u(φ)(y) = x`.

## Main definitions

* `CategoryTheory.GrothendieckTopology.Point.overElements`: the functor from the elements of the
  fibre functor of `Φ.over x` to those of `u`. It is initial.
* `CategoryTheory.GrothendieckTopology.Point.presheafFiberOverIso`: the fibre at `Φ` of a presheaf
  is the fibre at `Φ.over x` of its restriction to `C/U`.

## References

* [Stacks Project, Tag 04H2](https://stacks.math.columbia.edu/tag/04H2)
-/

@[expose] public section

namespace CategoryTheory.GrothendieckTopology.Point

open Limits Opposite

universe w v' v u' u

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (Φ : Point.{w} J) {X : C} (x : Φ.fiber.obj X)

/-- If `u(h)(y) = x` and `u(g)(z) = y`, then `u(g ≫ h)(z) = x`. -/
lemma map_comp_apply_eq {V : C} {h : V ⟶ X} {y : Φ.fiber.obj V} (hy : Φ.fiber.map h y = x)
    {W : C} {z : Φ.fiber.obj W} (g : W ⟶ V) (hg : Φ.fiber.map g z = y) :
    Φ.fiber.map (g ≫ h) z = x := by simp [hg, hy]

variable [LocallySmall.{w} C]

/-- The functor from the category of elements of the fibre functor of `Φ.over x` to that of the
fibre functor of `Φ`. -/
def overElements : (Φ.over x).fiber.Elements ⥤ Φ.fiber.Elements where
  obj u := Φ.fiber.elementsMk u.1.left u.2.val
  map f := Functor.Elements.homMk f.hom.left (congrArg Subtype.val f.map_val)

/-- The functor `overElements Φ x` is initial. -/
instance : (overElements Φ x).Initial :=
  Functor.initial_of_exists_of_isCofiltered _
    (fun d ↦ by
      refine ⟨Functor.elementsMk _ (Over.mk (IsCofiltered.minToLeft (Φ.fiber.elementsMk X x) d).hom)
        ⟨_, (FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).2
          (IsCofiltered.minToLeft (Φ.fiber.elementsMk X x) d).map_val⟩, ⟨?_⟩⟩
      exact IsCofiltered.minToRight (Φ.fiber.elementsMk X x) d)
    (fun {_} {c} s s' ↦
      ⟨Functor.elementsMk _ (Over.mk ((IsCofiltered.eqHom s s').hom ≫ c.obj.hom))
        ⟨_, (FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).2
          (map_comp_apply_eq Φ x
            ((FunctorToTypes.mem_fromOverSubfunctor_iff _ _ _).1 c.val.property) _
            (IsCofiltered.eqHom s s').map_val)⟩,
        Functor.Elements.homMk (Over.homMk (IsCofiltered.eqHom s s').hom)
          (Subtype.ext (IsCofiltered.eqHom s s').map_val),
        IsCofiltered.eq_condition s s'⟩)

variable (A : Type u') [Category.{v'} A] [HasColimitsOfSize.{w, w} A]

/-- The fibre at `Φ.over x` of the restriction to `C/U` of a presheaf on `C` is its fibre at `Φ`. -/
@[stacks 04H2 "the stalks, for presheaves"]
noncomputable def presheafFiberOverIso :
    (Functor.whiskeringLeft _ _ A).obj (Over.forget X).op ⋙ (Φ.over x).presheafFiber ≅
      Φ.presheafFiber :=
  Functor.isoWhiskerLeft ((Functor.whiskeringLeft _ _ A).obj (Functor.Elements.π Φ.fiber).op)
    (Functor.Final.colimIso (overElements Φ x).op)

end CategoryTheory.GrothendieckTopology.Point
