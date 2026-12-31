/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Noetherian/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary

/-!
# Noetherian spaces are locally Noetherian

## Main results

* `isLocallyNoetherianSpace_of_noetherianSpace`: a Noetherian space is locally Noetherian.
-/

@[expose] public section

open TopologicalSpace

/-- A Noetherian topological space is locally Noetherian. -/
theorem isLocallyNoetherianSpace_of_noetherianSpace
    (X : Type*) [TopologicalSpace X] [NoetherianSpace X] :
    IsLocallyNoetherianSpace X :=
  fun x ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ x, inferInstance⟩
