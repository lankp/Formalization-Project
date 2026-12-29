/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperExtFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFinite
public import Mathlib.CategoryTheory.Abelian.Injective.Ext
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.CategoryTheory.Linear.Yoneda
public import Mathlib.RingTheory.Finiteness.Basic
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import Preliminaries.CohomologyOnSites.Modules.GlobalSectionLinear
public import Mathlib.CategoryTheory.Triangulated.HomologicalFunctor
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.RingTheory.Finiteness.Finsupp
public import Mathlib.RingTheory.Noetherian.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentAscendingChain
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentIdealMeet
public import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Connected
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.Subobject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations

/-!
# Finiteness of the morphisms out of the structure sheaf on a proper algebraic space

Let `A` be a Noetherian ring and `X` a proper algebraic space over `Spec A`.  The modules on the
small étale site of `X` carry the `A`-linear structure in which `a ∈ A` acts by multiplication by
its image in the global functions of `X` (`AlgebraicGeometry.Space.modulesLinear`), and so does
`D(𝒪_X)`.  This file shows that for every coherent `𝒪_X`-module `F` and every `n` the `A`-module
`Hom_{D(𝒪_X)}(𝒪_X, F[n])` is finite: it is `Ext^n(𝒪_X, F)`, which is an `A`-linear quotient of
the cohomology of `Γ(X, I^•)` for an injective resolution `I^•` of `F`, that is of `H^n(X, F)`,
finite by Stacks 08AS.

## Main definitions

* `AlgebraicGeometry.Space.modulesLinear`: the `A`-linear structure on `𝒪_X`-modules.

## References

* [Stacks Project, Tag 08AS](https://stacks.math.columbia.edu/tag/08AS)
* [Stacks Project, Tag 0D0T](https://stacks.math.columbia.edu/tag/0D0T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Abelian DCAG.Cohomology.SiteModules

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable (A : Type u) [CommRing A] (B : BigFppfSite.{u}) (hA : B.Contains (Spec (.of A)))
    (X : (BigFppfOver B (Spec (.of A)) hA)ᵒᵖ ⥤ Type u)
    (hX : IsAlgebraicSpace B (Spec (.of A)) hA X)

/-- **The `A`-linear structure on the modules over an algebraic space over `Spec A`**: `a ∈ A`
acts by multiplication by its image under the structure morphism in the global functions of
`X` (`AlgebraicGeometry.Space.baseRingHom`). -/
@[instance_reducible]
def modulesLinear : Linear A (Modules.{u, u} B (Spec (.of A)) hA X hX) :=
  DCAG.SheafOfModules.linearOver _ (baseRingHom A B hA X hX)

attribute [local instance] modulesLinear

/-- The `𝒪`-modules on the small étale site of an algebraic space, at the universe of the
structure rings, have enough injectives. -/
local instance (priority := 5000) enoughInjectives_modules_ext
    (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F) :
    EnoughInjectives (Modules.{u, u} B S hS F hF) :=
  enoughInjectives_modules B S hS F hF

end AlgebraicGeometry.Space

end
