/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/OpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Category.TopCat.Opens

/-!
# An open subset as a topological space

## Main definitions

* `DCAG.Topology.openSubspace`: an open subset `U` of `X` as an object of `TopCat`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace DCAG.Topology

variable {X : TopCat.{u}} (U : Opens X)

/-- The open subset `U` of `X` with the induced topology. It is an abbreviation, so that the lemmas
on `Opens.toTopCat` apply. -/
abbrev openSubspace : TopCat.{u} := (Opens.toTopCat X).obj U

end DCAG.Topology
