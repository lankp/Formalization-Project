/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Modules/StalkRestrictScalarsDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.ChangeOfRings
public import Preliminaries.SheavesOfModules.StalkAcyclic
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk

/-!
# The stalk of a restriction of scalars in the derived category

## Main definitions

* `AlgebraicGeometry.SheafOfModules.derivedStalkFunctorRestrictScalarsCompIso`: the functor on
  derived categories of the stalk followed by a restriction of scalars is the composite of the
  functors on derived categories.

## References

* [Stacks Project, Tag 01AH](https://stacks.math.columbia.edu/tag/01AH)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry.SheafOfModules

variable {X : TopCat.{u}}
  {O O' : CategoryTheory.Sheaf (Opens.grothendieckTopology X) RingCat.{u}} (α : O ⟶ O') (x : X)

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction of scalars along the stalk of `α` is additive. -/
instance additive_restrictScalars_ringStalkMap_var :
    (ModuleCat.restrictScalars.{u}
      (SemilinearStalk.ringStalkMap α.hom x).hom).Additive :=
  ⟨fun {_ _} {_ _} ↦ rfl⟩

/-- Restriction of scalars along the stalk of `α` preserves finite limits. -/
instance preservesFiniteLimits_restrictScalars_ringStalkMap_var :
    PreservesFiniteLimits (ModuleCat.restrictScalars.{u}
      (SemilinearStalk.ringStalkMap α.hom x).hom) :=
  DCAG.PseudoCoherence.restrictScalars_preservesFiniteLimits
    (SemilinearStalk.ringStalkMap α.hom x).hom

/-- Restriction of scalars along the stalk of `α` preserves finite colimits. -/
instance preservesFiniteColimits_restrictScalars_ringStalkMap_var :
    PreservesFiniteColimits (ModuleCat.restrictScalars.{u}
      (SemilinearStalk.ringStalkMap α.hom x).hom) :=
  DCAG.PseudoCoherence.restrictScalars_preservesFiniteColimits
    (SemilinearStalk.ringStalkMap α.hom x).hom

/-- The stalk preserves finite colimits. -/
instance preservesFiniteColimits_stalkFunctor_var :
    PreservesFiniteColimits (stalkFunctor O' x) :=
  have := AlgebraicGeometry.SheafOfModules.stalkFunctor_preservesColimits O' x
  inferInstance

/-- The functor on derived categories of the stalk followed by a restriction of scalars is the
composite of the functors on derived categories. -/
def derivedStalkFunctorRestrictScalarsCompIso :
    (stalkFunctor O' x ⋙
        ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap α.hom x).hom).mapDerivedCategory ≅
      (stalkFunctor O' x).mapDerivedCategory ⋙
        (ModuleCat.restrictScalars.{u}
          (SemilinearStalk.ringStalkMap α.hom x).hom).mapDerivedCategory :=
  DCAG.DerivedCategoryComparisons.mapDerivedCategoryCompIso
    (stalkFunctor O' x)
    (ModuleCat.restrictScalars.{u} (SemilinearStalk.ringStalkMap α.hom x).hom)

end AlgebraicGeometry.SheafOfModules

end
