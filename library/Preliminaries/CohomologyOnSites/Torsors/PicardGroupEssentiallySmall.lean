/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Torsors/PicardGroupEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsitePicard
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.Algebra.FiveLemma
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExactSequences
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Abelian.Exact
public import Preliminaries.CohomologyOnSites.Torsors.PicardGroupOfARingedSite
public import Preliminaries.ModulesOnSites.DenseSubsiteRingedSite
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall

/-!
# First cohomology of the units and the Picard group of an essentially small ringed site

`DCAG.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup` proves Tag 040E for a ringed
site all three of whose universes agree. That excludes the small étale ringed site of an
algebraic space, which is a `RingedSite.{u + 1, u, u}`. This file removes the restriction for a
ringed site whose underlying category is essentially small at the universe of the sections of
its structure sheaf, which is the case for the small étale site.

## Implementation notes

The route is the repo's standard one for this situation, the same as in
`AlgebraicGeometry.RingedSite.isInvertible_of_isFiniteLocallyFreeOfRank_one_of_essentiallySmall`:
restrict to a small model of the site, where the existing statement applies, and carry both
sides back. The small model and its topology are that file's
`AlgebraicGeometry.RingedSite.smallFunctor` and `AlgebraicGeometry.RingedSite.smallTopology`,
reused here rather than restated; that restriction of abelian sheaves along the comparison
functor is an equivalence with no size hypothesis, because that functor is the functor of
`CategoryTheory.Equivalence.sheafCongr`, is its
`AlgebraicGeometry.RingedSite.isEquivalence_sheafPushforward_smallFunctor`.

The two transports are `DCAG.Cohomology.DenseSubsite.hAddEquiv` for the cohomology of the
units and `AlgebraicGeometry.RingedSite.picardGroupDenseRestrictAddEquiv` for the Picard group;
that the restricted ringed site has the restricted units sheaf as its sheaf of units is
`AlgebraicGeometry.RingedSite.unitsAddSheaf_denseRestrict`, which holds by `rfl`, and that it is
locally ringed is `AlgebraicGeometry.RingedSite.isLocallyRinged_denseRestrict`.

Instances about the small model's topology are bridged by assignment rather than by instance
search, because `AlgebraicGeometry.RingedSite.denseRestrict` is deliberately opaque.

## References

* [Stacks Project, Tag 040E](https://stacks.math.columbia.edu/tag/040E)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU), the Comparison Lemma
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

universe a w u₁ v₁

namespace DCAG.Cohomology.Torsors.Generators

variable (X : RingedSite.{u₁, v₁, w}) [EssentiallySmall.{w} X.C]

/-- The ringed site on a small model of the underlying site of `X`: all three of its universes
are the universe `w` of the sections of the structure sheaf, so the statements proved for a
ringed site with equal universes apply to it. -/
abbrev smallModelRingedSite : RingedSite.{w, w, w} :=
  RingedSite.denseRestrict (RingedSite.smallTopology X) X (RingedSite.smallFunctor X)

end DCAG.Cohomology.Torsors.Generators

end
