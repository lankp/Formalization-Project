/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SingleDegreeRankOpenInt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SingleDegreeRankOpenUniversal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.PseudoCoherentAndFiniteTorDimension
public import SchemeTheory.Descent.QuasiCoherent.GaloisDescentEquivalence

/-!
# Sheaves of modules on an empty scheme

A sheaf of modules on an empty scheme is zero: there is only one morphism between any two such
sheaves.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isZero_of_isEmpty`: a sheaf of modules on an empty scheme is
  zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance 10000] HasDerivedCategory.standard

variable {X : Scheme.{u}}

/-! ### Sheaves of modules on an empty scheme -/

/-- **A sheaf of modules on an empty scheme is zero.** There is only one morphism between any two
such sheaves (`DCAG.Descent.modules_hom_subsingleton_of_isEmpty`), so the identity is zero. -/
theorem isZero_of_isEmpty {Z : Scheme.{u}} [IsEmpty Z] (F : Z.Modules) : IsZero F :=
  (IsZero.iff_id_eq_zero F).2
    ((DCAG.Descent.modules_hom_subsingleton_of_isEmpty F F).elim _ _)

end AlgebraicGeometry.Scheme.Modules

end
