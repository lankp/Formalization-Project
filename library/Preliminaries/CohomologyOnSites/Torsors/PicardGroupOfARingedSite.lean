/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Torsors/PicardGroupOfARingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.PreservesLocallyBijective
public import Preliminaries.ModulesOnSites.Sheaf.Picard
public import Preliminaries.ModulesOnSites.Sheaf.TensorSheafCoherence
public import Mathlib.Algebra.Category.Grp.EquivalenceGroupAddGroup
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.Algebra.Category.Grp.ForgetCorepresentable
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.ExtClass
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Sites.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Tactic.Group
public import Preliminaries.ModulesOnSites.InvertibleRankOne
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.Algebra.Category.Ring.Adjunctions
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SheavesOfModules.Invertible
import Preliminaries.Tags.StacksAttribute

/-!
# First cohomology of the units and the Picard group of a locally ringed site

Let `(C, O)` be a locally ringed site. Sending an invertible `O`-module to the torsor of its
local generators is a bijection from the Picard group of `O` onto the isomorphism classes of
torsors under the sheaf of units `O^*`, and it is additive because the tensor product of two
local generators is a local generator of the tensor product. Composing with the classification
of torsors by first cohomology gives the canonical isomorphism of abelian groups
`H^1(C, O^*) = Pic(O)`.

## Implementation notes

The Picard group used is `DCAG.SheafOfModules.Picard.PicardGroup`, the small model of the
skeleton of the category of invertible modules carrying Tag 040C; a Picard class is sent to the
generator-torsor class of the chosen representative of its skeleton class, and
`picardToTorsorClasses_classOf` says this agrees with the generator torsor of any representative.

Additivity is proved by exhibiting, for two invertible modules, an equivariant map from the
product of their generator torsors to the generator torsor of their tensor product; that the
tensor product of two local generators is again one is checked by comparing the multiplication
map on the slice site with the multiplication maps of the two factors, which is where local
bijectivity of the sheafification map of the tensor presheaf is used. The resulting addition
formula for torsor classes is `torsorClass_add_of_equivariant`, deduced from naturality of the
classification of Tag 03AJ in the coefficient sheaf applied to the sum of the two projections.

Triviality of the kernel is Tag 03AI: a class in the kernel has a trivial generator torsor, and a
global section of the trivial torsor gives a compatible family of local generators, that is, a
section of the module by which multiplication is an isomorphism over every object.

The tensor product of local generators is split into a universe-general part and a part that is
not.  `DCAG.Cohomology.Torsors.Generators.tensorSheafOfModules`,
`DCAG.Cohomology.Torsors.Generators.tensorSection` and
`DCAG.Cohomology.Torsors.Generators.tensorSection_restrict` are stated over a ringed site whose
objects and morphisms live in universes unrelated to the universe of its structure rings, which
is what the small étale ringed site of an algebraic space,
`AlgebraicGeometry.RingedSite.{u + 1, u, u}`, needs; the rest of the file, including
`DCAG.Cohomology.Torsors.Generators.tensorSection_bijective`, is over
`AlgebraicGeometry.RingedSite.{u, u, u}`.

Reading `tensorSection_bijective` over `AlgebraicGeometry.RingedSite.{u + 1, u, u}` is not a
matter of universe arguments: its proof descends through `Sheaf (X.J.over U) (Type u)`, and the
type-valued sheaf condition in the module universe forces that universe to dominate the site's
own.  Carrying the descent in `AddCommGrpCat.{u}` instead would avoid the constraint -- the
comparison `k` is additive in the scalar, so it is a morphism of presheaves of abelian groups
over the slice, and `R` can be taken through `forget₂ CommRingCat AddCommGrpCat` -- but it then
needs `HasWeakSheafify (X.J.over V) AddCommGrpCat.{u}` and
`(X.J.over V).WEqualsLocallyBijective AddCommGrpCat.{u}` on every slice, which this project
carries as hypotheses rather than deriving, and which the small étale site has only for `X.J`
itself.

## References

* [Stacks Project, Tag 040E](https://stacks.math.columbia.edu/tag/040E)
* [Stacks Project, Tag 03AI](https://stacks.math.columbia.edu/tag/03AI)
* [Stacks Project, Tag 03AJ](https://stacks.math.columbia.edu/tag/03AJ)
* [Stacks Project, Tag 040C](https://stacks.math.columbia.edu/tag/040C)
* [Stacks Project, Tag 01CT](https://stacks.math.columbia.edu/tag/01CT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite MonoidalCategory

universe u v w u'

namespace DCAG.Cohomology.Torsors.Generators

/-! ### From Picard classes to torsor classes -/

/-- The abelian group structure on the Picard group of a ringed site, named here because
instance search does not find it through the universe constraints of a ringed site.

Not `local`: every consumer of `DCAG.Cohomology.Torsors.Generators.h1UnitsAddEquivPicardGroup`
has to write down the Picard group of a ringed site, and so needs this bridge too. -/
@[sga "6 X 5.1"]
instance picardGroupAddCommGroup (X : RingedSite.{u, v, w})
    [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
    [HasWeakSheafify X.J AddCommGrpCat.{w}] :
    AddCommGroup (DCAG.SheafOfModules.Picard.PicardGroup X.O.obj
      (DCAG.SheafOfModules.Tensor.ringSheaf X.O).2) :=
  DCAG.SheafOfModules.Picard.instAddCommGroupPicardGroup X.O.obj
    (DCAG.SheafOfModules.Tensor.ringSheaf X.O).2

end DCAG.Cohomology.Torsors.Generators

end
