/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/CurryPostcomp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Functor.Currying
public import Mathlib.CategoryTheory.Whiskering

/-!
# Currying a functor on a product postcomposed with a functor
-/

@[expose] public section

namespace CategoryTheory.Functor

universe v₁ v₂ v v' u₁ u₂ u u'

variable {C₁ : Type u₁} {C₂ : Type u₂} {D : Type u} {E : Type u'}
  [Category.{v₁} C₁] [Category.{v₂} C₂] [Category.{v} D] [Category.{v'} E]

/-- Postcomposing a bifunctor `G` with `H` is the currying of the composite of `H` with the
uncurried `G`. -/
@[simps!]
def curryObjUncurryObjCompIso (G : C₁ ⥤ C₂ ⥤ D) (H : D ⥤ E) :
    G ⋙ (whiskeringRight C₂ D E).obj H ≅ curry.obj (uncurry.obj G ⋙ H) :=
  NatIso.ofComponents (fun _ ↦ NatIso.ofComponents (fun _ ↦ Iso.refl _))

end CategoryTheory.Functor

end
