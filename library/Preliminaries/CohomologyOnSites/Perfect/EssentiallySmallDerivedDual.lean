/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/Perfect/EssentiallySmallDerivedDual.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorDual
public import Preliminaries.DerivedCategories.Dualizing.MapDerivedCategory
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.ModulesOnSites.Sheaf.DenseSubsitePicard
public import Preliminaries.ModulesOnSites.SmallDenseRestriction
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits

/-!
# The derived category of an essentially small ringed site and of its small model

Let `(C, O)` be a ringed site whose underlying category is essentially small at the universe of
the sections of `O`, such as the small étale site of an algebraic space. Restricting sheaves of
modules to a small model of `C` is an equivalence of categories, hence induces an equivalence of
derived categories. So constructions for a ringed site in one universe, such as the derived internal
Hom, carry over to `(C, O)`.

## Main definitions

* `AlgebraicGeometry.RingedSite.smallModelModulesEquivalence`: restriction of sheaves of modules
  to the small model, as an equivalence.
* `AlgebraicGeometry.RingedSite.smallModelDerivedEquivalence`: the induced equivalence of derived
  categories.

## Implementation notes

The small model and its ringed site are `AlgebraicGeometry.RingedSite.denseRestrictSmall`, and
restriction of sheaves of modules to it is `AlgebraicGeometry.RingedSite.denseRestrictModules`. It
is fully faithful, and essentially surjective because restriction of abelian sheaves to the small
model is an equivalence
(`AlgebraicGeometry.RingedSite.isEquivalence_sheafPushforward_smallFunctor`).

## References

* [Stacks Project, Tag 08JD](https://stacks.math.columbia.edu/tag/08JD)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 00XU](https://stacks.math.columbia.edu/tag/00XU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe c u

namespace AlgebraicGeometry.RingedSite

attribute [local instance] HasDerivedCategory.standard

variable (X : RingedSite.{c, u, u}) [EssentiallySmall.{u} X.C]
  [HasSheafify X.J AddCommGrpCat.{u}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **Restriction of sheaves of modules to a small model of the site, as an equivalence.** -/
def smallModelModulesEquivalence :
    SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ≌
      SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (AlgebraicGeometry.RingedSite.denseRestrictSmall X).O) :=
  haveI := isEquivalence_sheafPushforward_smallFunctor X
  haveI : (denseRestrictModules (smallTopology X) X (smallFunctor X)).IsEquivalence := {}
  (denseRestrictModules (smallTopology X) X (smallFunctor X)).asEquivalence

/-- Restriction of sheaves of modules to the small model is an additive functor. -/
instance : (smallModelModulesEquivalence X).functor.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- The inverse of restriction of sheaves of modules to the small model is an additive functor. -/
instance : (smallModelModulesEquivalence X).inverse.Additive :=
  Functor.additive_of_preserves_binary_products _

/-- **The derived categories of a ringed site and of its small model are equivalent**, by the
equivalence induced by restriction of sheaves of modules. -/
def smallModelDerivedEquivalence :
    DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf X.O)) ≌
      DerivedCategory (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf
        (AlgebraicGeometry.RingedSite.denseRestrictSmall X).O)) :=
  CategoryTheory.Equivalence.mapDerivedCategory (smallModelModulesEquivalence X)

end AlgebraicGeometry.RingedSite

end
