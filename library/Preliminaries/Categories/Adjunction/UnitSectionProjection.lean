/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Adjunction/UnitSectionProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Adjunction.Basic

/-!
# A map applied to an equality
-/

@[expose] public section

namespace DCAG.CategoryTheory

universe t t'

/-- A map applied to an equality; `congrArg` with the equality first, so that the types are known
before the map is read. -/
theorem proj_congr {T : Sort t} {T' : Sort t'} {w w' : T} (h : w = w') (pr : T → T') :
    pr w = pr w' :=
  congrArg pr h

end DCAG.CategoryTheory

end
