/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineBaseChange/DerivedIsoLocality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic

/-!
# Isomorphisms in `D(𝒪_X)` are local on `X`

Restriction of `𝒪_X`-modules to an open subscheme `U` of a scheme `X` is exact and induces a functor
`D(𝒪_X) ⥤ D(𝒪_U)`. For an open covering these functors jointly reflect isomorphisms. The derived
categories are instance arguments, so any model can be used.

## Main results

* `DCAG.AlgebraicGeometry.AffineBaseChange.isIso_derived_of_isIso_restrict`: the criterion for an
  open covering.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u w w'

namespace DCAG.AlgebraicGeometry.AffineBaseChange

/-- A morphism of `D(𝒪_X)` whose restriction to every member of an open covering of the scheme `X`
is an isomorphism is an isomorphism. -/
theorem isIso_derived_of_isIso_restrict {X : Scheme.{u}} [HasDerivedCategory.{w} X.Modules]
    {I : Type*} (U : I → X.Opens) (hU : IsOpenCover U)
    [∀ i, HasDerivedCategory.{w'} (U i).toScheme.Modules]
    {M N : DerivedCategory X.Modules} (φ : M ⟶ N)
    (h : ∀ i, IsIso ((Scheme.Modules.restrictFunctor (U i).ι).mapDerivedCategory.map φ)) :
    IsIso φ := by
  rw [DerivedCategory.isIso_iff]
  intro n
  refine AlgebraicGeometry.Scheme.Modules.isIso_of_isIso_restrict _ U hU fun i ↦ ?_
  exact ((Scheme.Modules.restrictFunctor (U i).ι).isIso_mapDerivedCategory_map_iff φ).mp (h i) n

end DCAG.AlgebraicGeometry.AffineBaseChange

end
