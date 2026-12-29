/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/MorphismOfSites/TopologicalComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Mathlib.Topology.Sheaves.Functors
import Preliminaries.Tags.EgaSgaAttribute

/-! # A continuous map of topological spaces is a morphism of sites

Let `f : X ⟶ Y` be a continuous map of topological spaces and give `X` and `Y` the small Zariski
sites `X_Zar`, `Y_Zar` of Stacks 00VJ, i.e. the lattices of open sets with the topology generated
by open coverings (`TopologicalSpace.Opens.grothendieckTopology`).  Stacks 00X2 considers the
functor `u : Y_Zar ⥤ X_Zar`, `V ↦ f⁻¹(V)`, which is `TopologicalSpace.Opens.map f`, and asserts:
`u` is continuous, the site-theoretic pushforward `u^s` is the topological `f_*`, the
site-theoretic
pullback `u_s` is the topological `f⁻¹`, and `u_s` is exact — so `u` defines a morphism of sites
`X_Zar → Y_Zar`.

## Main results

* `DCAG.ZariskiSite.isMorphismOfSites_opensMap`: `u = Opens.map f` defines a morphism of sites
  `X_Zar → Y_Zar`; equivalently `u_s = f⁻¹` is exact.

Tags covered: 00X2.
-/

@[expose] public section

namespace DCAG.ZariskiSite

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

variable {X Y : TopCat.{u}} (f : X ⟶ Y)

/-- **Stacks 00X2.** The functor `u = Opens.map f : Y_Zar ⥤ X_Zar`, `V ↦ f⁻¹(V)`, defines a
morphism of sites `X_Zar → Y_Zar`: it is continuous, and the induced pullback `u_s = f⁻¹` on
sheaves of sets is exact.

Continuity is Mathlib's instance for `Opens.map f` and the Zariski topologies.  For exactness the
example argues that `u_s ≅ f⁻¹` is exact because `f⁻¹` is; here it is obtained from the criterion
of Stacks 00X5 (`CategoryTheory.Functor.isMorphismOfSites_of_representablyFlat`), whose hypothesis
`RepresentablyFlat (Opens.map f)` holds because the categories `I_V^u` of Stacks 00VC are the
lattices of open `W ⊆ Y` with `V ⊆ f⁻¹(W)`, which are closed under intersection and contain
`W = Y`. -/
@[stacks 00X2,
  sga "4 IV 4.1.1" "morphism of topoi Top(f)",
  sga "4 III 1.9.1" "continuity of f^{-1}"]
theorem isMorphismOfSites_opensMap :
    (Opens.map f).IsMorphismOfSites (Opens.grothendieckTopology Y)
      (Opens.grothendieckTopology X) :=
  Functor.isMorphismOfSites_of_representablyFlat (Opens.map f) _ _

end DCAG.ZariskiSite
