/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/PseudoCoherentComplex/PerfectBoundedCoherent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherentComplex.QuasiCompactBounded
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
import Preliminaries.Tags.StacksAttribute

/-!
# Perfect complexes have bounded coherent cohomology

On a Noetherian scheme, a perfect object is in `D^b_Coh(𝒪_X)`.

## Main results

* `DCAG.AlgebraicGeometry.PerfectCohomology.isBoundedCoherent_of_isPerfect`

## References

* [Stacks Project, Tag 0FXU](https://stacks.math.columbia.edu/tag/0FXU)
* [Stacks Project, Tag 0FEP](https://stacks.math.columbia.edu/tag/0FEP)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open SheafOfModules

universe u d

namespace DCAG.AlgebraicGeometry.PerfectCohomology

/-- A perfect object on a Noetherian scheme has bounded coherent cohomology. -/
@[stacks 0FXU "perfect_bounded_coherent"]
theorem isBoundedCoherent_of_isPerfect
    (X : Scheme.{u}) [IsNoetherian X]
    [HasDerivedCategory.{d} (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace)]
    (K : DerivedCategory (StrictlyPerfect.OXMod.{u, u} X.toRingedSpace))
    (hK : RingedSpace.IsPerfect (X := X.toRingedSpace) K) :
    DerivedCategoryB.derivedCategoryBBounded
      (fun M : StrictlyPerfect.OXMod.{u, u} X.toRingedSpace ↦ M.IsCoherent) K := by
  obtain ⟨a, b, ha, hb⟩ := exists_isGE_isLE_of_isPerfect X K hK
  exact ⟨⟨⟨a, (DerivedCategory.isGE_iff K a).1 ha⟩, ⟨b, (DerivedCategory.isLE_iff K b).1 hb⟩⟩,
    fun n ↦ isCoherent_homology X K hK n⟩

end DCAG.AlgebraicGeometry.PerfectCohomology

end
