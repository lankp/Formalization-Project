/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Point/OpensConservativeFamily.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Points
public import Preliminaries.SitesAndSheaves.Point.ConservativeFamily

/-!
# The site of a topological space has enough points

## Main results

* `Opens.hasConservativeFamily_grothendieckTopology`: the points of a topological space are a
  conservative family of points of the site of its open sets.

## References

* [Stacks Project, Tag 00YK](https://stacks.math.columbia.edu/tag/00YK)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace Opens

/-- The site of open sets of a topological space has enough points. -/
@[sga "4 IV 7.8" "(c)", sga "4 IV 9.8.2" "f), special case"]
theorem hasConservativeFamily_grothendieckTopology (X : TopCat.{u}) :
    (grothendieckTopology X).HasConservativeFamily.{u} :=
  (GrothendieckTopology.hasConservativeFamily_iff_exists _).2
    ⟨_, isConservativeFamilyOfPoints_pointsGrothendieckTopology X⟩

end Opens
