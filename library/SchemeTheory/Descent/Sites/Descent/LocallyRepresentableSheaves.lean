/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Descent/LocallyRepresentableSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Descent.DescentData
public import Mathlib.Combinatorics.Quiver.ReflQuiver

/-!
# The components of an isomorphism of descent data

## Main definitions

* `CategoryTheory.Pseudofunctor.DescentData.objIso`: an isomorphism of descent data gives an
  isomorphism of each component.
-/

@[expose] public section

open CategoryTheory Opposite Limits

universe t w₁ w₂ v u u'

namespace CategoryTheory

namespace Pseudofunctor.DescentData

variable {C : Type u} [Category.{v} C] {F : Pseudofunctor (LocallyDiscrete Cᵒᵖ) Cat.{w₁, w₂}}
  {ι : Type t} {S : C} {X : ι → C} {f : ∀ i, X i ⟶ S}

/-- The isomorphism of the `i`-th components given by an isomorphism of descent data. -/
@[simps]
def objIso {D₁ D₂ : F.DescentData f} (e : D₁ ≅ D₂) (i : ι) : D₁.obj i ≅ D₂.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := by rw [← comp_hom, e.hom_inv_id, id_hom]
  inv_hom_id := by rw [← comp_hom, e.inv_hom_id, id_hom]

end Pseudofunctor.DescentData

end CategoryTheory
