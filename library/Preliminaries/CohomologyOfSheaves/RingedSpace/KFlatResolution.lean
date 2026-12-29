/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RingedSpace/KFlatResolution.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.KFlat.ResolutionExists
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# K-flat resolutions of complexes of modules on a ringed space

A ringed space is a ringed site: the site is the poset of its open sets with the open-cover
topology, and the structure sheaf is unchanged. So the K-flat resolutions built on a ringed site
in `DCAG.Ch21.Sec17.ExistsKFlatResolution` are available for complexes of
`𝒪_X`-modules on a ringed space, with no transport of the statement in between.

## Main definitions

* `AlgebraicGeometry.RingedSpace.ringedSite`: a ringed space, read as a ringed site.

## Implementation notes

No comparison functor is needed and no isomorphism of categories is invoked.
`structureSheafRing X` and
`AlgebraicGeometry.RingedSite.ringSheaf (ringedSite X)` are the same term — both are
`X.sheaf` composed with `forget₂ CommRingCat RingCat` and sheafified — the instance argument
recording that this composition is again a sheaf being a proposition, so the two spellings are
equal by `rfl` and the categories of modules are literally the same category. In particular
`DCAG.SheafOfModules.IsKFlat X.sheaf` is a predicate on
`CochainComplex (SheafOfModules (structureSheafRing X)) ℤ` on the nose.

`ringedSite` is an abbreviation rather than a definition, so that instance search sees through
its structure projections: the standing hypotheses below are stated at `X.sheaf` and the
ringed-site statement consumes them at `(ringedSite X).O`, which is the same sheaf but only
after a projection is reduced.

The instance arguments are those of the ringed-site statement, read at the site of open sets:
sheafification of abelian groups, and additivity of the tensor product of `𝒪_X`-modules in each
variable together with the countable direct sums forming the total complexes. They are the
standing hypotheses of the whole K-flatness development and are not discharged here.

As on a ringed site, the conclusion is K-flatness together with the quasi-isomorphism and not
the termwise flatness and termwise surjectivity that [Stacks, Tag 06YF] also asserts, so no tag
is placed.

## References

* [Stacks Project, Tag 06YF](https://stacks.math.columbia.edu/tag/06YF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

namespace AlgebraicGeometry.RingedSpace

universe u

/-- A ringed space, read as a ringed site: the underlying category is the poset of open sets,
the topology is the open-cover topology, and the structure sheaf is unchanged. -/
public abbrev ringedSite (X : RingedSpace.{u, u}) :
    AlgebraicGeometry.RingedSite.{u, u, u} where
  C := Opens X.carrier
  J := Opens.grothendieckTopology X.carrier
  O := X.sheaf

end AlgebraicGeometry.RingedSpace

end
