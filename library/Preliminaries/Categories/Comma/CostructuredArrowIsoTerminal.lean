/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Comma/CostructuredArrowIsoTerminal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-!
# Terminal objects of a full subcategory
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe v₁ v₂ u₁ u₂

namespace CategoryTheory

namespace ObjectProperty

variable {C : Type u₁} [Category.{v₁} C] {P : ObjectProperty C}

/-- An object of a full subcategory which is terminal in the ambient category is terminal in the
full subcategory. -/
def isTerminalOfIsTerminalObj (A : P.FullSubcategory) (h : IsTerminal A.obj) :
    IsTerminal A :=
  IsTerminal.ofUniqueHom (fun B ↦ ObjectProperty.homMk (h.from B.obj))
    (fun _ m ↦ ObjectProperty.hom_ext _ (h.hom_ext m.hom (h.from _)))

end ObjectProperty

end CategoryTheory

end
