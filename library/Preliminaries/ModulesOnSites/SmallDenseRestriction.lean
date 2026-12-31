/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Torsors/PicardGroupEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; one definition, with its name in
the namespace of ringed sites; docstrings.
-/
module

public import Mathlib.CategoryTheory.Abelian.Refinements
public import Preliminaries.ModulesOnSites.DenseSubsiteRingedSite
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall

/-!
# The restriction of a ringed site to an equivalent small category

Let `X` be a ringed site whose category is equivalent to a small one. The restriction of the
topology and of the structure sheaf to that category is a ringed site with small objects and
morphisms. The small étale site of an algebraic space is an example.

## Main definitions

* `AlgebraicGeometry.RingedSite.denseRestrictSmall`: the ringed site on the small category.

## Implementation notes

`AlgebraicGeometry.RingedSite.smallModel` is the same ringed site for equal universes of
morphisms and sections.  Here the two are arbitrary, and the lemmas on `denseRestrict` apply.

## References

* [Stacks Project, Tag 03A0](https://stacks.math.columbia.edu/tag/03A0)
-/

@[expose] public noncomputable section

universe w u v

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w}) [CategoryTheory.EssentiallySmall.{w} X.C]

/-- The ringed site on a small category equivalent to that of `X`. -/
abbrev denseRestrictSmall : RingedSite.{w, w, w} :=
  denseRestrict (smallTopology X) X (smallFunctor X)

end AlgebraicGeometry.RingedSite

end
