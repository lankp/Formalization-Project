/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/SiblingFunctors/Decomposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Approximation.OpenSubscheme
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PerfectApproximation.Defs
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.CategoryTheory.Abelian.SerreClass.Localization
public import Preliminaries.Categories.Functor.NatIsoMonoEpi
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.RestrictionCoverShortExact
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.ClosedSupportPerfect
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalRepresentation
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryBounded
public import Preliminaries.DerivedCategories.HomotopyCategory.AdjunctionComparison
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
public import Preliminaries.Injectives.KInjective.RightDerivedCriterion
public import Preliminaries.ModulesOnSites.RingedSpace.RestrictTransitive
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# An exact functor on bounded derived categories is triangulated

## Main definitions

* `CategoryTheory.Functor.mapDerivedCategoryBoundedCompιIso`: the action of an exact functor on
  bounded derived categories is the restriction of its action on derived categories.

## Main results

* `CategoryTheory.Functor.isTriangulated_mapDerivedCategoryBounded`: it is a triangulated functor.

## References

* [Stacks Project, Tag 0G0C](https://stacks.math.columbia.edu/tag/0G0C)
* [Stacks Project, Tag 0FZW](https://stacks.math.columbia.edu/tag/0FZW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe w w' v v' u u'

/-! ### Additivity of the derived form of a natural transformation -/

namespace CategoryTheory.Functor

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {D : Type u'} [Category.{v'} D] [Abelian D] [HasDerivedCategory.{w'} D]
  (F : C ⥤ D) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- The action of an exact functor on bounded derived categories, followed by the inclusion of
`D^b`, is the inclusion of `D^b` followed by the action on unbounded derived categories. -/
def mapDerivedCategoryBoundedCompιIso :
    F.mapDerivedCategoryBounded ⋙ DerivedCategory.Bounded.ι ≅
      DerivedCategory.Bounded.ι ⋙ F.mapDerivedCategory :=
  Iso.refl _

/-- The action of an exact functor on bounded derived categories commutes with the shift: it does
so after composition with the fully faithful inclusion of `D^b`, where it becomes the action on
unbounded derived categories. -/
noncomputable instance commShift_mapDerivedCategoryBounded :
    F.mapDerivedCategoryBounded.CommShift ℤ :=
  Functor.CommShift.ofComp F.mapDerivedCategoryBoundedCompιIso ℤ

/-- The isomorphism `mapDerivedCategoryBoundedCompιIso` commutes with the shifts. -/
instance natTransCommShift_mapDerivedCategoryBoundedCompιIso :
    NatTrans.CommShift F.mapDerivedCategoryBoundedCompιIso.hom ℤ :=
  Functor.CommShift.ofComp_compatibility _ _

/-- The action of an exact functor on bounded derived categories is a triangulated functor. -/
instance isTriangulated_mapDerivedCategoryBounded : F.mapDerivedCategoryBounded.IsTriangulated :=
  (Functor.isTriangulated_iff_comp_right F.mapDerivedCategoryBoundedCompιIso).2 inferInstance

end CategoryTheory.Functor

namespace AlgebraicGeometry

/-! ### Orthogonal decompositions of an abelian category -/

open scoped ZeroObject

attribute [local instance] Abelian.hasFiniteBiproducts

-- `CategoryTheory.catToReflQuiver` is a second instance path from `Category` to `Quiver`; when it
-- is the one chosen for the `⟶` in the types of `proj` and `incl`, rewriting with them fails.
attribute [-instance] CategoryTheory.catToReflQuiver

end AlgebraicGeometry
