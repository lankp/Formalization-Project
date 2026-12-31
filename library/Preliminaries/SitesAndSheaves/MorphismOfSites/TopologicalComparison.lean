/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSites/TopologicalComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Continuous maps as morphisms of sites

## Main results

* `DCAG.ZariskiSite.isMorphismOfSites_opensMap`: for a continuous map `f : X ⟶ Y`, the functor
  `V ↦ f⁻¹(V)` is a morphism between the sites of open subsets.

## References

* [Stacks Project, Tag 00X2](https://stacks.math.columbia.edu/tag/00X2)
-/

@[expose] public section

namespace DCAG.ZariskiSite

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- Let `f : X ⟶ Y` be a continuous map. The functor `V ↦ f⁻¹(V)` is a morphism from the site of
open subsets of `X` to that of `Y`. -/
@[stacks 00X2,
  sga "4 IV 4.1.1" "morphism of topoi Top(f)",
  sga "4 III 1.9.1" "continuity of f^{-1}"]
theorem isMorphismOfSites_opensMap :
    (Opens.map f).IsMorphismOfSites (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X) :=
  Functor.isMorphismOfSites_of_representablyFlat (Opens.map f) _ _

end DCAG.ZariskiSite
