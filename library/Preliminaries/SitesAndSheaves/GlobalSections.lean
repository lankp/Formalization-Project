/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Products

/-!
# Global sections of a presheaf of sets

The global sections of a presheaf of sets `F` on `C` are the morphisms `* ⟶ F` from the final
presheaf, whose values are singletons.

## Main definitions

* `CategoryTheory.Presheaf.isTerminalConstPUnit`: the constant presheaf at a singleton is final.

## References

* [Stacks Project, Tag 06UN](https://stacks.math.columbia.edu/tag/06UN)
-/

@[expose] public section

namespace CategoryTheory.Presheaf

open Limits Opposite

universe w v u

variable {C : Type u} [Category.{v} C]

/-- The constant presheaf at a singleton is the final presheaf. -/
@[stacks 06UN]
def isTerminalConstPUnit :
    IsTerminal ((Functor.const Cᵒᵖ).obj (PUnit.{w + 1})) :=
  Functor.isTerminalConst Cᵒᵖ Types.isTerminalPUnit

end CategoryTheory.Presheaf
