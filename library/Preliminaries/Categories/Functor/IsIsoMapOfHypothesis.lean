/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Functor/IsIsoMapOfHypothesis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Iso

/-!
# A functor carries an isomorphism to an isomorphism
-/

@[expose] public section

namespace CategoryTheory.Functor

universe v₁ v₂ u₁ u₂

/-- A functor carries an isomorphism to an isomorphism. This is `CategoryTheory.Functor.map_isIso`
with an explicit hypothesis, for morphisms at which instance search fails, as in derived categories.
-/
public theorem isIso_map_of_isIso {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]
    (F : C ⥤ D) {A B : C} (f : A ⟶ B) (hf : IsIso f) : IsIso (F.map f) :=
  have := hf
  inferInstance

end CategoryTheory.Functor

end
