/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/CoarserTopology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite

/-!
# A ringed site for a coarser topology

A sheaf of rings for a topology is a sheaf for every coarser topology.

## Main definitions

* `AlgebraicGeometry.RingedSite.ofLe`: a ringed site with a coarser topology.

## References

* [Stacks Project, Tag 0F17](https://stacks.math.columbia.edu/tag/0F17)
* [Stacks Project, Tag 093Y](https://stacks.math.columbia.edu/tag/093Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u v w r

namespace AlgebraicGeometry.RingedSite

/-- The ringed site with the same category and structure sheaf and a coarser topology. -/
abbrev ofLe (S : RingedSite.{u, w, r}) {J' : GrothendieckTopology S.C} (h : J' ≤ S.J) :
    RingedSite.{u, w, r} where
  C := S.C
  J := J'
  O := ⟨S.O.obj, S.O.property.of_le h⟩

end AlgebraicGeometry.RingedSite

end
