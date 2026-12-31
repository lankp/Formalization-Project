/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/ExtensionByZero/RestrictionOfKInjectives.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Preliminaries.Tags.StacksAttribute
import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Preadditive.Injective.Preserves
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZeroExact
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
import Preliminaries.Tags.StacksAttribute

/-!
# Restriction of K-injective complexes to an open subspace

Let `X` be a topological space, `O` a sheaf of rings on `X` and `U ⊆ X` an open subset. Restriction
to `U` is right adjoint to the exact functor `j_!`, so it carries K-injective complexes of
`O`-modules to K-injective complexes ([Stacks, Tag 08BS]) and injective `O`-modules to injective
ones.

## Main results

* `ExtensionByZeroModules.isKInjective_jStar`: restriction to an open subspace preserves
  K-injective complexes of sheaves of modules.
* `ExtensionByZeroModules.preservesInjectiveObjects_jStar`: restriction to an open subspace
  preserves injective objects.

## References

* [Stacks Project, Tag 08BS](https://stacks.math.columbia.edu/tag/08BS)
* [Stacks Project, Tag 08BJ](https://stacks.math.columbia.edu/tag/08BJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace ExtensionByZeroModules

variable {X : TopCat.{u}} (U : Opens X)
variable (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u})

/-- Restriction to an open subspace preserves K-injective complexes of sheaves of modules. -/
@[stacks 08BS]
instance isKInjective_jStar
    (I : CochainComplex (SheafOfModules.{u} O) ℤ) [I.IsKInjective] :
    CochainComplex.IsKInjective
      (((jStar U O).mapHomologicalComplex (ComplexShape.up ℤ)).obj I) :=
  CochainComplex.isKInjective_mapHomologicalComplex_of_exact
    (jStar U O) (jShriek U O) (jShriekAdjunction U O) I

/-- Restriction to an open subspace preserves injective objects. -/
instance preservesInjectiveObjects_jStar : (jStar U O).PreservesInjectiveObjects :=
  preservesInjectiveObjects_of_isExact _ (jShriek U O) (jShriekAdjunction U O)
    ⟨jShriek_preservesFiniteLimits U O, inferInstance⟩

end ExtensionByZeroModules
