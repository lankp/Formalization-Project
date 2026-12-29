/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Comma/CostructuredArrowIsoTerminal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Terminal objects presented by an isomorphism

Two small facts about terminal objects used when a site is read at a representable object.

* A costructured arrow `S(Y) ⟶ X` which is an *isomorphism* is terminal in
  `CategoryTheory.CostructuredArrow S X`, for `S` fully faithful.  Mathlib's
  `CategoryTheory.CostructuredArrow.mkIdTerminal` is the case `X = S(Y)` with the identity; the
  general case is what an étale chart presented by an isomorphism `F ≅ yoneda.obj T` needs,
  since there the arrow is the inverse of that isomorphism and not an identity.
* An object of a full subcategory which is terminal in the ambient category is terminal in the
  full subcategory.

## Main results

* `CategoryTheory.ObjectProperty.isTerminal_of_isTerminal_obj`
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace ObjectProperty

variable {C : Type u₁} [Category.{v₁} C] {P : ObjectProperty C}

/-- **An object of a full subcategory which is terminal in the ambient category is terminal in
the full subcategory**: the morphisms are the same. -/
def isTerminal_of_isTerminal_obj (A : P.FullSubcategory) (h : IsTerminal A.obj) :
    IsTerminal A :=
  IsTerminal.ofUniqueHom (fun B => ObjectProperty.homMk (h.from B.obj))
    (fun _ m => ObjectProperty.hom_ext _ (h.hom_ext m.hom (h.from _)))

end ObjectProperty

end CategoryTheory

end
