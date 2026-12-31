/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.RegularCharacterization
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ClosedEmbeddingProjectionFormulaComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RegularBoundedCoherentPerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.CoherentCharacterization
public import SchemeTheory.CohomologyOfSchemes.Duality.ExtensionZeroCoherent.DeligneSystemHom

/-!
# Finite-dimensional spaces of morphisms on a regular proper scheme

On a regular scheme `X` proper over a field `k` the space of morphisms between two bounded complexes
with coherent cohomology is finite-dimensional: the first one is perfect ([Stacks, Tag 0FDC]), and
AxiomMath has the statement for a perfect complex and a bounded coherent one ([Stacks, Tag 0FYD]).

## Main results

* `AlgebraicGeometry.finiteDimensional_hom_shift_of_isRegular`: `Hom(A, B[n])` is
  finite-dimensional for `A` and `B` in `D^b_coh(X)`.

## References

* [Stacks, Tags 0FDC, 0FYD]
-/

public section

open CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.DerivedVarieties DCAG.AlgebraicGeometry.PerfectCohomology

universe u

namespace AlgebraicGeometry

attribute [local instance] HasDerivedCategory.standard

variable {k : Type u} [Field k] (X : Over (Spec (.of k))) [IsProper X.hom]

/-- **`Hom(A, B⟦n⟧)` is finite-dimensional** for `A` and `B` in `D^b_coh(X)`, with `X` regular and
proper over the field `k`. -/
theorem finiteDimensional_hom_shift_of_isRegular (hX : IsRegular X.left)
    {A B : DerivedCategory X.left.Modules} (hA : boundedCoherentDerived X.left A)
    (hB : boundedCoherentDerived X.left B) (n : ℤ) :
    letI : Linear k X.left.Modules := modulesLinear k X
    FiniteDimensional k (A ⟶ B⟦n⟧) :=
  (CoherentCharacterization.hasFiniteTotalExt_of_derivedCategoryBBounded X B hB A
    (isPerfect_of_isBoundedCoherent_of_isRegular hX A hA)).1 n

end AlgebraicGeometry
