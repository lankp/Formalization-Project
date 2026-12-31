/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/OpensMapFinal.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-!
# Preimages of open subsets form a final functor

## Main results

* `DCAG.Topology.final_opensMap`: the functor `V ↦ f⁻¹(V)` between the open subsets, for a
  continuous map `f`, is final.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace DCAG.Topology

/-- The functor `V ↦ f⁻¹(V)` from the open subsets of `Y` to those of `X` is final, for a continuous
map `f : X ⟶ Y`. -/
theorem final_opensMap {X Y : TopCat.{u}} (f : X ⟶ Y) : (Opens.map f).Final :=
  final_of_representablyFlat _

end DCAG.Topology
