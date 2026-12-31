/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Cohomology.HypercohomologySpectralSequence.Convergence
public import Preliminaries.CohomologyOfSheaves.ModuleComparison.CohomologyPresheafComparison
public import Preliminaries.CohomologyOfSheaves.Vanishing.SpectralSpaces
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.DerivedCategories.Duality.DerivedAmplitude.UpperBounds
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections.CohomologyAtTheTerminalObject
public import SchemeTheory.MoreOnGroupoidSchemes.SectionsOnIntersection

/-!
# Cohomology of modules above the Krull dimension

The analogue of Grothendieck's vanishing theorem for quasi-compact and quasi-separated schemes,
which need not be Noetherian.

## Main results

* `AlgebraicGeometry.isZero_rightDerivedPlus_groupSections_of_topologicalKrullDim_le`: on a
  quasi-compact and quasi-separated scheme of Krull dimension at most $d$, the cohomology of
  every module vanishes in degrees greater than $d$.

## Implementation notes

The derived categories are the standard model.

## References

* [Stacks, Tag 0A3G]
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.Cohomology.FilteredComplex

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace AlgebraicGeometry

/-- On a quasi-compact and quasi-separated scheme $X$ of Krull dimension at most $d$, the cohomology
$H^p(X, M)$ of every $\mathcal{O}_X$-module $M$ vanishes for $p > d$: the underlying space is
spectral, and the underlying abelian sheaf has no cohomology above $d$ by
`DCAG.CohomologyVanishing.subsingleton_sheafH_above_topologicalKrullDim` ([Stacks, Tag 0A3G]),
read as the right derived functors of global sections through
`DCAG.Cohomology.TerminalCohomology.subsingleton_H_iff_subsingleton_H'_top`,
`DCAG.Cohomology.ModuleComparison.isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf` and
`DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff`. -/
theorem isZero_rightDerivedPlus_groupSections_of_topologicalKrullDim_le (X : Scheme.{u})
    [CompactSpace X] [QuasiSeparatedSpace X] {d : ℕ}
    (hdim : topologicalKrullDim X ≤ (d : WithBot ℕ∞))
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (p : ℤ) (hp : (d : ℤ) < p) :
    IsZero (((groupSections X).rightDerivedPlus p).obj M) := by
  have : SpectralSpace X := {}
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, (n : ℤ) = p := ⟨p.toNat, Int.toNat_of_nonneg (by lia)⟩
  refine (DCAG.DerivedIndexing.isZero_rightDerivedPlus_obj_iff (groupSections X) rfl M).2
    ((DCAG.Cohomology.ModuleComparison.isZero_rightDerivedSections_iff_isZero_cohomologyPresheaf
      (Opens.grothendieckTopology X) X.ringCatSheaf (⊤ : Opens X) n M).2 ?_)
  have := (DCAG.Cohomology.TerminalCohomology.subsingleton_H_iff_subsingleton_H'_top
    ((SheafOfModules.toSheaf X.ringCatSheaf).obj M) n).1
    (DCAG.CohomologyVanishing.subsingleton_sheafH_above_topologicalKrullDim _ d n hdim
      (by lia))
  exact AddCommGrpCat.isZero_of_subsingleton _

end AlgebraicGeometry
