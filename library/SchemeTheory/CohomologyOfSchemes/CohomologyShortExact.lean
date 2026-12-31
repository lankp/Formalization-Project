/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.Divisors.NormInvertible.TensorGenerator
public import SchemeTheory.Divisors.NormInvertible.PullbackGenerator
public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.CommutativeAlgebra.LinearAlgebra.DimensionOfExact
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.EulerCharAdditivity.Basic

/-!
# Dimensions of cohomology along a short exact sequence

For a short exact sequence $0 \to F_1 \to F_2 \to F_3 \to 0$ of coherent modules on a scheme $X$
proper over a field $k$, the long exact sequence of cohomology bounds the dimension of each
cohomology group by those of its two neighbors.

## Main results

* `AlgebraicGeometry.finrank_cohomologyOverField_le_add_of_shortExact`:
  $h^p(F_2) \leq h^p(F_1) + h^p(F_3)$.
* `AlgebraicGeometry.finrank_cohomologyOverField_X₁_zero_le_of_shortExact`:
  $h^0(F_1) \leq h^0(F_2)$.
* `AlgebraicGeometry.finrank_cohomologyOverField_succ_le_add_of_shortExact`:
  $h^{p+1}(F_1) \leq h^p(F_3) + h^{p+1}(F_2)$.

## Implementation notes

The long exact sequence is AxiomMath's
`AlgebraicGeometry.exists_cohomologyOverField_longExactSequence` (Stacks, Tag 010Q), finite
dimensionality is `AlgebraicGeometry.finiteDimensional_cohomologyOverField_of_isProper`
(Stacks, Tag 02O6).

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 010Q, 02O6.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  {S : ShortComplex X.Modules}

/-- For a short exact sequence of modules on a proper `k`-scheme with coherent outer terms,
$h^p(F_2) \leq h^p(F_1) + h^p(F_3)$. -/
theorem finrank_cohomologyOverField_le_add_of_shortExact (hS : S.ShortExact) [S.X₁.IsCoherent]
    [S.X₃.IsCoherent] (p : ℕ) :
    Module.finrank k (cohomologyOverField k f S.X₂ p) ≤
      Module.finrank k (cohomologyOverField k f S.X₁ p) +
        Module.finrank k (cohomologyOverField k f S.X₃ p) := by
  obtain ⟨_, _, hab, _, _⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have := finiteDimensional_cohomologyOverField_of_isProper k f S.X₁ p
  have := finiteDimensional_cohomologyOverField_of_isProper k f S.X₃ p
  exact Module.finrank_le_add_of_exact (hab p)

/-- For a short exact sequence of modules on a proper `k`-scheme with coherent middle term,
$h^0(F_1) \leq h^0(F_2)$. -/
theorem finrank_cohomologyOverField_X₁_zero_le_of_shortExact (hS : S.ShortExact) [S.X₂.IsCoherent] :
    Module.finrank k (cohomologyOverField k f S.X₁ 0) ≤
      Module.finrank k (cohomologyOverField k f S.X₂ 0) := by
  obtain ⟨_, hinj, _, _, _⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have := finiteDimensional_cohomologyOverField_of_isProper k f S.X₂ 0
  exact LinearMap.finrank_le_finrank_of_injective (f := (cohomologyOverFieldMap k f S.f 0).hom)
    hinj

/-- For a short exact sequence of coherent modules on a proper `k`-scheme,
$h^{p+1}(F_1) \leq h^p(F_3) + h^{p+1}(F_2)$. -/
theorem finrank_cohomologyOverField_succ_le_add_of_shortExact (hS : S.ShortExact)
    [S.X₂.IsCoherent] [S.X₃.IsCoherent] (p : ℕ) :
    Module.finrank k (cohomologyOverField k f S.X₁ (p + 1)) ≤
      Module.finrank k (cohomologyOverField k f S.X₃ p) +
        Module.finrank k (cohomologyOverField k f S.X₂ (p + 1)) := by
  obtain ⟨d, _, _, _, hd⟩ := exists_cohomologyOverField_longExactSequence k f hS
  have := finiteDimensional_cohomologyOverField_of_isProper k f S.X₃ p
  have := finiteDimensional_cohomologyOverField_of_isProper k f S.X₂ (p + 1)
  exact Module.finrank_le_add_of_exact (hd p)

end AlgebraicGeometry
