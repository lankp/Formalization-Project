/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/InternalHom/DerivedCategoryHoms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Topology.Sheaves.Module
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.RestrictionOfKInjectives
public import Preliminaries.CohomologyOfSheaves.InternalHom.Defs
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction

/-!
# Modules on the slice site and on an open subspace

## Main results

* `DCAG.SheafOfModules.sheafOfModulesEquivOver_functor_additive`: for an open `U` of a space with a
  sheaf of rings, the equivalence between modules on the slice site over `U` and modules on the open
  subspace `U` is additive.

## References

* [Stacks Project, Tag 0A8R](https://stacks.math.columbia.edu/tag/0A8R)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace DCAG.SheafOfModules

attribute [local instance] HasDerivedCategory.standard

/-- The equivalence between modules on the slice site over `U` and modules on the open subspace `U`
is additive. -/
instance sheafOfModulesEquivOver_functor_additive {X : TopCat.{u}} (U : Opens X)
    (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) :
    (U.sheafOfModulesEquivOver O).functor.Additive :=
  ⟨fun {_ _} _ _ ↦ rfl⟩

end DCAG.SheafOfModules
