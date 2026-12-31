/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/PerfectIsCompactCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.Duality.CompactGeneration.QcqsPerfectGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RepresentativeIndependence
public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import SchemeTheory.Divisors.Transform.PerfectComplexCharts

/-!
# Quasi-coherent complexes on the empty scheme

## Main results

* `DCAG.Duality.PerfectCompact.isZero_of_isEmpty`: every object of `D_QCoh(𝒪_Y)` is zero if `Y` is
  empty.
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated ZeroObject

universe u

namespace DCAG.Duality.PerfectCompact

open DCAG.Duality.OpenImmersion DCAG.Duality.QcqsGeneration

/-- An object of `D_QCoh(𝒪_Y)` over the empty scheme is zero. -/
theorem isZero_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y]
    (K : DCAG.Duality.quasiCoherentDerivedCategory Y) : IsZero K :=
  isZero_fullSubcategory_of_isZero_obj ((DerivedCategory.isZero_iff_forall_isZero_homology _).2
    fun _ => SheafOfModules.isZero_of_isZero_stalk
      Y.ringCatSheaf _ fun y => isEmptyElim y)

end DCAG.Duality.PerfectCompact

end
