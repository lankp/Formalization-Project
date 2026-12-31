/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.ClosedImmersionNormalizedStalk
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.CohenMacaulayRings
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedHomologyRange
public import Preliminaries.CommutativeAlgebra.KrullDimensionNat

/-!
# The top degree of a normalized dualizing complex

The depth of a Noetherian local ring is read off from its normalized dualizing complex.

## Main results

* `Dualizing.IsNormalizedDualizingComplex.exists_depth_eq_and_isGreatest`: the top degree of a
  normalized dualizing complex of a Noetherian local ring `A` is $-\operatorname{depth}(A)$.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A7U, 0AWR.
-/

public section

open CategoryTheory CategoryTheory.Limits IsLocalRing

universe u

attribute [local instance 10000] HasDerivedCategory.standard

namespace Dualizing

/-- Let `A` be a Noetherian local ring with a normalized dualizing complex `ω`.  The depth of `A` is
finite, and $-\operatorname{depth}(A)$ is the largest degree in which `ω` has nonzero cohomology.

AxiomMath's `Dualizing.depth_eq_least_nonzero_homology` (Stacks 0AWR) gives the largest degree
$\le 0$, and `ω` has no cohomology in positive degrees by its
`Dualizing.mem_Icc_of_not_isZero_homology` (Stacks 0A7U). -/
theorem IsNormalizedDualizingComplex.exists_depth_eq_and_isGreatest {A : Type u} [CommRing A]
    [IsNoetherianRing A] [IsLocalRing A] {ω : DerivedCategory (ModuleCat.{u} A)}
    (hω : IsNormalizedDualizingComplex.{u, u} ω) :
    ∃ δ : ℕ, Module.depth A (maximalIdeal A) A = δ ∧
      IsGreatest {i : ℤ | ¬ IsZero ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) i).obj ω)}
        (-δ) := by
  obtain ⟨δ, hδ, hdepth⟩ := depth_eq_least_nonzero_homology ω
    (DCAG.Duality.isNormalizedDualizingComplex_ulift_zero_of_isNormalizedDualizingComplex hω)
  refine ⟨δ, hdepth, hδ.1, fun i hi ↦ ?_⟩
  obtain ⟨d, hd⟩ := exists_natCast_eq_ringKrullDim A
  have h₀ := (mem_Icc_of_not_isZero_homology ω hω d hd i hi).2
  have hm : (-i).toNat ∈ {j : ℕ | ¬ IsZero
      ((DerivedCategory.homologyFunctor (ModuleCat.{u} A) (-(j : ℤ))).obj ω)} := by
    rwa [Set.mem_ofPred_eq, Int.toNat_of_nonneg (by lia), neg_neg]
  have := hδ.2 hm
  lia

end Dualizing
