/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpacesEtaleCounitFork.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Defs
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The fork of a morphism and its fibre product

## Main results

* `CategoryTheory.Presheaf.fork_condition_of_isPullback`: the two restrictions of a presheaf along
  the projections of `Y ×_X Y` agree on `P(X)`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v v' w w' u

namespace CategoryTheory.Presheaf

/-- The two restrictions of a presheaf along the projections of `Y ×_X Y` agree on `P(X)`. -/
theorem fork_condition_of_isPullback {C : Type v} [Category.{v'} C] {A : Type w}
    [Category.{w'} A] (P : Cᵒᵖ ⥤ A) {X Y Z : C} {g : Y ⟶ X} {p q : Z ⟶ Y}
    (hpb : IsPullback p q g g) :
    P.map g.op ≫ P.map p.op = P.map g.op ≫ P.map q.op := by
  rw [← P.map_comp, ← P.map_comp, ← op_comp, ← op_comp, hpb.w]

end CategoryTheory.Presheaf

end
