/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.GlobalSections
public import Preliminaries.Tags.StacksAttribute

/-!
# Global sections of a presheaf of sets

The *global sections* of a presheaf of sets `F` on `C` form the set
`Γ(C, F) = Mor_{PSh(C)}(*, F)`, where `*` is the final object of the category of presheaves on
`C`, the presheaf sending every object to a singleton.

## Main definitions

* `CategoryTheory.Presheaf.isTerminalConstPUnit`: the presheaf constant at a singleton is final.
-/

@[expose] public section

namespace CategoryTheory.Presheaf

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C]

/-- The presheaf constant at a singleton is the final object of the category of presheaves
on `C`. -/
@[stacks 06UN]
def isTerminalConstPUnit :
    IsTerminal ((Functor.const Cᵒᵖ).obj (PUnit.{w + 1})) :=
  Functor.isTerminalConst Cᵒᵖ Types.isTerminalPUnit

end CategoryTheory.Presheaf
