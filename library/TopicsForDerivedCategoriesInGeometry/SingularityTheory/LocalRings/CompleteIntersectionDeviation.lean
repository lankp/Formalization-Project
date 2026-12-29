/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.CompleteIntersectionPoincareSeries
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.DeviationQuotient

/-!
# The deviations of a complete intersection

For a complete intersection ring `R` of embedding dimension `e` and codimension `c`, the deviations
are $\varepsilon_1(R)=e$, $\varepsilon_2(R)=c$ and $\varepsilon_n(R)=0$ for $n\ge3$: the completion
of `R` is the quotient of a regular local ring by a regular sequence of `c` elements of the square
of the maximal ideal, and the deviations of such a quotient are known.

## Main results

* `LocalCompleteIntersection.exists_ringKrullDim_add_eq_and_deviation_eq`: the deviations.
* `LocalCompleteIntersection.deviation_eq_zero_of_isCompleteIntersectionRing`: they vanish from
  degree three on.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Theorems 7.3.2 and 7.3.3,
  Proposition 7.1.6.

## Tags

complete intersection, deviations
-/

public section

universe u

open IsLocalRing

namespace LocalCompleteIntersection

variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The deviations of a complete intersection ring `R` with $c=\operatorname{codim}R$, that is
$\dim R+c$ is the embedding dimension: $\varepsilon_1(R)$ is the embedding dimension,
$\varepsilon_2(R)=c$, and $\varepsilon_n(R)=0$ for $n\ge3$. -/
theorem exists_ringKrullDim_add_eq_and_deviation_eq (h : IsCompleteIntersectionRing R) :
    ∃ c : ℕ, ringKrullDim R + c = (maximalIdeal R).spanFinrank ∧
      ∀ n ≠ 0, deviation R n =
        if n = 1 then ((maximalIdeal R).spanFinrank : ℤ) else if n = 2 then (c : ℤ) else 0 := by
  obtain ⟨S, _, _, φ, rs, hφ, hreg, hker, hrs2, hd, hc⟩ :=
    exists_isRegular_ofList_eq_ker_adicCompletion R h
  refine ⟨rs.length, hc, fun n hn ↦ ?_⟩
  rw [← deviation_adicCompletion R, deviation_eq_add_of_ker_eq_ofList φ hφ rs hreg hker hrs2 hn,
    deviation_of_isRegularLocalRing S hn, hd]
  rcases eq_or_ne n 1 with rfl | h1
  · simp
  · rw [ite_eq_right h1, ite_eq_right h1, zero_add]

/-- **[Avr98, Theorem 7.3.3], (i) implies (iii).** The deviations $\varepsilon_n(R)$ of a complete
intersection ring `R` vanish for $n\ge3$. -/
theorem deviation_eq_zero_of_isCompleteIntersectionRing (h : IsCompleteIntersectionRing R) {n : ℕ}
    (hn : 3 ≤ n) : deviation R n = 0 := by
  obtain ⟨c, -, hc⟩ := exists_ringKrullDim_add_eq_and_deviation_eq R h
  rw [hc n (by lia), ite_eq_right (by lia), ite_eq_right (by lia)]

end LocalCompleteIntersection
