/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.EventualExtVanishing
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexCoverCriterion
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedModelOnAffineLocalBase
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.ProperOverLocalBase
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UbiquityCompleteLocal
import Preliminaries.MoreOnAlgebra.Catenary.Formal

/-!
# Dualizing complexes on the spectrum of a complete local ring

The spectrum of a complete Noetherian local ring has a dualizing complex.  This is AxiomMath's
theorem on the ring, stated for schemes.

## Main results

* `AlgebraicGeometry.exists_isDualizingComplex_spec_of_isAdicComplete`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 0BFR.

## Tags

dualizing complex, complete local ring
-/

public section

open CategoryTheory DCAG.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

/-- The spectrum of a complete Noetherian local ring has a dualizing complex.  For the ring this is
`Dualizing.exists_isDualizingComplex_of_isPrecomplete_maximalIdeal` ([Stacks, Tag 0BFR]). -/
theorem exists_isDualizingComplex_spec_of_isAdicComplete (A : Type u) [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] [IsAdicComplete (IsLocalRing.maximalIdeal A) A] :
    ∃ ω : quasiCoherentDerivedCategory (Spec (.of A)), IsDualizingComplex ω.obj := by
  let := HasDerivedCategory.standard (ModuleCat.{u} A)
  obtain ⟨ω, K, hK, hω⟩ := exists_isNormalizedDualizingComplex_isTildeModelOnAnyModel_spec A
    (Dualizing.exists_isDualizingComplex_of_isPrecomplete_maximalIdeal A)
  exact ⟨ω, isDualizingComplex_of_isTildeModelOn_top hK.1 hω⟩

end AlgebraicGeometry
