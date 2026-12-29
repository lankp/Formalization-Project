/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Linear
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Center.Preadditive
public import Mathlib.CategoryTheory.Center.Linear
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Ideal.Defs
public import Mathlib.RingTheory.Nilpotent.Basic
public import Preliminaries.DerivedCategories.HomotopyLimit
public import Preliminaries.Tags.StacksAttribute

/-!
# Derived completeness on a ringed site

A derived sheaf of modules is complete along a sheaf of ideals when, on every slice site, the
derived inverse limit of multiplication by each local ideal section vanishes.

## Implementation notes

The site, coefficient ring, and module universes are independent. An ideal sheaf is a submodule
of the structure sheaf as a module over itself. The condition `T(K|_U, f) = 0` is expressed using
the equivalent invertibility of the Milnor difference map `1 - f·shift` on the countable product,
that is by `IsDerivedCompleteAt`. Multiplication by `f` is the natural endomorphism of module
sheaves given by a section over a terminal object of the slice site. Restriction uses the functor
induced on derived categories by the exact restriction functor, so it is independent of a
representative. The exactness data and the existence of the countable product are included in the
predicate's specification. The characterizing lemma and invariance under isomorphism are the basic
API for full subcategories of complete derived objects.

This predicate is the ringed-site analogue of the predicate `IsDerivedComplete` for an ideal of a
commutative ring acting on a linear category; the two are different objects and are kept apart by
the namespace.

## References

* [Stacks Project, Tag 0999](https://stacks.math.columbia.edu/tag/0999)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped IsMulCommutative

attribute [local instance] HasDerivedCategory.standard

universe u v r w

namespace AlgebraicGeometry.RingedSite

/-- Sheafification in any module universe containing the site universes. -/
instance moduleHasSheafify
    {C : Type u} [Category.{v} C] [Small.{w} C] [LocallySmall.{w} C]
    (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{w} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall J

/-- Sheafification detects local bijections in the enlarged module universe. -/
instance moduleWEqualsLocallyBijective
    {C : Type u} [Category.{v} C] [Small.{w} C] [LocallySmall.{w} C]
    (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  let C' := SmallModel.{w} C
  let e : C ≌ C' := equivSmallModel.{w} C
  let J' : GrothendieckTopology C' := e.inverse.inducedTopology J
  let : SmallCategory C' := inferInstance
  have : J'.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.transport J J' e.inverse
    (Functor.IsDenseSubsite.coverPreserving _ _ _)

end AlgebraicGeometry.RingedSite
