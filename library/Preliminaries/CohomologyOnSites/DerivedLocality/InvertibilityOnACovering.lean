/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedLocality/InvertibilityOnACovering.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules and docstrings.
-/
module

public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Preliminaries.CohomologyOnSites.Slice.RestrictionOfComplexes
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology
public import Preliminaries.ModulesOnSites.OverFunctorExact
public import Preliminaries.ModulesOnSites.QcohRestrictEquiv.IsoLocality

/-!
# Invertibility in the derived category of modules is local on a covering family

## Main results

* `DCAG.Cohomology.isIso_of_isIso_mapDerivedCategory_overFunctor`: let `R` be a sheaf of rings on a
  site. A morphism of `D(R)` is an isomorphism if its restrictions to the slices over the members of
  a covering of the final object are.
-/

public section

open CategoryTheory Limits Opposite

universe w v₁ u₁ u

namespace DCAG.Cohomology

variable {C : Type u₁} [Category.{v₁} C] [HasBinaryProducts C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}
  [HasSheafify J AddCommGrpCat.{u}] [J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasDerivedCategory.{w} (SheafOfModules.{u} R)]

/-- Let the family `Y` cover the final object of the site. A morphism `f` of `D(R)` is an
isomorphism if its restriction to the slice over each `Y i` is. -/
theorem isIso_of_isIso_mapDerivedCategory_overFunctor
    {ι : Type*} {Y : ι → C} (hY : J.CoversTop Y)
    [∀ i, HasSheafify (J.over (Y i)) AddCommGrpCat.{u}]
    [∀ i, (J.over (Y i)).WEqualsLocallyBijective AddCommGrpCat.{u}]
    [∀ i, HasDerivedCategory.{w} (SheafOfModules.{u} (R.over (Y i)))]
    [∀ i, (SheafOfModules.overFunctor.{u} R (Y i)).Additive]
    {E F : DerivedCategory (SheafOfModules.{u} R)} (f : E ⟶ F)
    (h : ∀ i, IsIso ((SheafOfModules.overFunctor.{u} R (Y i)).mapDerivedCategory.map f)) :
    IsIso f := by
  rw [DerivedCategory.isIso_iff]
  intro n
  refine DCAG.AlgebraicGeometry.QcohRestrictEquiv.isIso_of_isIso_over hY _ fun i ↦ ?_
  exact ((SheafOfModules.overFunctor.{u} R (Y i)).isIso_mapDerivedCategory_map_iff f).mp (h i) n

end DCAG.Cohomology

end
