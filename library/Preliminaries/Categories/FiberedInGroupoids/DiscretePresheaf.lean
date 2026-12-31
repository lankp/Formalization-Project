/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/FiberedInGroupoids/DiscretePresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Category.Cat
public import Mathlib.CategoryTheory.Groupoid.Grpd.Basic
public import Mathlib.CategoryTheory.Groupoid.Discrete

/-!
# Types as discrete groupoids

`CategoryTheory.typeToGrpd` is Mathlib's `CategoryTheory.typeToCat` with values in groupoids. It
turns a presheaf of sets into a presheaf of groupoids, and so into a category fibred in groupoids
with discrete fibres. -/

@[expose] public section

namespace CategoryTheory

universe u

/-- A type, regarded as a groupoid: its discrete category. -/
def typeToGrpd : Type u ⥤ Grpd.{u, u} where
  obj X := Grpd.of (Discrete X)
  map f := (typeToCat.map f).toFunctor
  map_id X := congrArg Cat.Hom.toFunctor (typeToCat.map_id X)
  map_comp f g := congrArg Cat.Hom.toFunctor (typeToCat.map_comp f g)

end CategoryTheory

end
