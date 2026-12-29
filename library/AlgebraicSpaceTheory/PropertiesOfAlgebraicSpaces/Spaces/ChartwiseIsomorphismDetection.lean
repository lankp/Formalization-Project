/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartwiseIsomorphismDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartBaseChangeVanishingChartRing
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjectsLocalizing
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.ChaoticComparisonMorphism
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons
public import Preliminaries.ModulesOnSites.Presheaf.SliceAdjunctions
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.CartesianObjects
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Limits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.BrownRepresentability
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.CohomologyOnSites.ModulesOnACategory.PullbackQuasiCoherentBaseChange
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.CategoryTheory.Adjunction.Additive
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRingsAdjunction

/-!
# Étale charts detect isomorphisms of modules on an algebraic space

A morphism of sheaves of modules on a site is invertible as soon as every one of its modules of
sections is, because the forgetful functor to presheaves of modules is fully faithful and a
morphism of presheaves of modules with invertible components has the inverse components for an
inverse.  On the small étale site of an algebraic space `Y` the sections over a chart `V` are
the sections of the restriction of the module along the étale structure morphism of `V`, so the
same statement reads: a morphism of `𝒪_Y`-modules is invertible as soon as its restriction to
every étale scheme chart of `Y` is.

That is the form in which the invertibility of a comparison map of `𝒪_Y`-modules is checked
étale-locally on `Y`, and it is the companion, for isomorphisms, of
`AlgebraicGeometry.Space.isZero_iff_forall_isZero_etaleModulePullback_chartToSpace`, which is
the same statement for the zero module.

## Main results

* `DCAG.SheafOfModules.isIso_val_app_of_isIso_freeModuleUniverse`: the converse direction,
  sections of an invertible morphism, at a free module universe.

## Implementation notes

The chart statement is proved by reading the restriction to `V` over the *identity* chart of
the algebraic space that `V` represents, where the sections of the restriction are the sections
over `V` on the nose.  That is
`AlgebraicGeometry.Space.etaleModulePullback_chartToSpace_map_val_app_idEtaleChart`, which is
stated at the module universe of the structure rings, so the chart statements below are stated
there too;  the two statements about an arbitrary site leave the module universe free.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace DCAG.SheafOfModules

/-- The sections of an invertible morphism of sheaves of modules are invertible:  reading
sections over an object is a functor.

`DCAG.SheafOfModules.isIso_val_app_of_isIso` is this statement with the module universe tied
to the universe of the structure rings;  this one leaves it free, which is what the chart
statements of this tree need. -/
theorem isIso_val_app_of_isIso_freeModuleUniverse {C : Type*} [Category* C]
    {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : _root_.SheafOfModules.{m} R} (φ : M ⟶ N) [IsIso φ]
    (U : Cᵒᵖ) : IsIso (φ.val.app U) :=
  inferInstanceAs (IsIso ((_root_.SheafOfModules.evaluation R U).map φ))

end DCAG.SheafOfModules

end
