/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForMathlib.RingTheory.KrullDimension.NatCast
import FourierMukai.ForMathlib.RingTheory.LocalRing.ComplexityPoincareSeries
import FourierMukai.ForStacks.RingTheory.LocalCompleteIntersection.PoincareSeries
import FourierMukai.Tags.Attribute

/-!
# Betti numbers and complexity of the residue field of a complete intersection

For a complete intersection ring $R$ with residue field $k$, embedding dimension $e$ and
codimension $r = e - \dim R$, the Poincaré series is $P^R_k(t) = (1 + t)^e / (1 - t^2)^r$, the
Betti numbers are $\beta_n^R(k) = \sum_{i=0}^{e-r}\binom{e-r}{i}\binom{n+r-1-i}{r-1}$ and the
complexity of $k$ is $r$.  In particular the Betti numbers of $k$ have polynomial growth.

## Main results

* `LocalCompleteIntersection.poincareSeries_residueField_mul_one_sub_sq_pow_eq`: the Poincaré
  series.
* `LocalCompleteIntersection.bettiNumber_residueField_eq_sum`: the Betti numbers.
* `LocalCompleteIntersection.complexity_residueField`: the complexity.
* `LocalCompleteIntersection.hasPolynomialGrowth_bettiNumber_of_isCompleteIntersectionRing`: the
  direction "only if" of [Lan26l, Lemma 2.1].

## Implementation notes

The embedding dimension is `(maximalIdeal R).spanFinrank`, and the codimension is the `c` with
`ringKrullDim R + c = (maximalIdeal R).spanFinrank`.

## References

* [Lan26l] P. Lank, *Local complete intersections are derived invariant*, Lemma 2.1.
* [Avr98] L. L. Avramov, *Infinite free resolutions*, Remark 8.1.1 (2), Theorem 8.1.2.

## Tags

complete intersection, Betti number, complexity, polynomial growth
-/

universe u

open IsLocalRing

namespace LocalCompleteIntersection

variable (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]

/-- The Poincaré series of the residue field `k` of a complete intersection ring `R` of
codimension `c` and embedding dimension $e$ satisfies $P^R_k(t)\,(1 - t^2)^c = (1 + t)^e$
([Avr98, Remark 8.1.1 (2)]: "equality holds in (1) if and only if $R$ is a complete
intersection", where (1) is $P^R_k(t) \preccurlyeq (1 + t)^e / (1 - t^2)^r$). -/
theorem poincareSeries_residueField_mul_one_sub_sq_pow_eq (h : IsCompleteIntersectionRing R)
    (c : ℕ) (hc : ringKrullDim R + c = (maximalIdeal R).spanFinrank) :
    poincareSeries R (ResidueField R) * (1 - PowerSeries.X ^ 2) ^ c =
      (1 + PowerSeries.X) ^ (maximalIdeal R).spanFinrank := by
  obtain ⟨c', hc', h'⟩ :=
    exists_ringKrullDim_add_eq_and_poincareSeries_residueField_mul_one_sub_sq_pow_eq R h
  obtain ⟨m, hm⟩ := exists_natCast_eq_ringKrullDim R
  rw [hm] at hc hc'
  have h1 : m + c = (maximalIdeal R).spanFinrank := by exact_mod_cast hc
  have h2 : m + c' = (maximalIdeal R).spanFinrank := by exact_mod_cast hc'
  rwa [show c = c' by lia]

/-- The Betti numbers of the residue field `k` of a complete intersection ring `R` of
codimension $c + 1$ and dimension $m$ are
$\beta_n^R(k) = \sum_i \binom{m}{i}\binom{n-i+c}{c}$, the sum over $0 \le i \le \min(m, n)$
([Avr98, Remark 8.1.1 (2)]: "In that case, $\operatorname{cx}_R k = r = \operatorname{codim} R$,
and $\beta_n^R(k) = \sum_{i=0}^{e-r}\binom{e-r}{i}\binom{n+r-1-i}{r-1}$ for $n \ge 0$", with
$r = c + 1$ and $e - r = m$; the printed binomial coefficient vanishes for $i > n$). -/
theorem bettiNumber_residueField_eq_sum (h : IsCompleteIntersectionRing R) (c m : ℕ)
    (hc : ringKrullDim R + (c + 1 : ℕ) = (maximalIdeal R).spanFinrank)
    (hm : ringKrullDim R = m) (n : ℕ) :
    bettiNumber R (ResidueField R) n =
      ∑ i ∈ Finset.range (min m n + 1), m.choose i * (n - i + c).choose c := by
  have hd : m + (c + 1) = (maximalIdeal R).spanFinrank := by
    rw [hm] at hc
    exact_mod_cast hc
  refine bettiNumber_eq_sum_of_poincareSeries_mul_one_sub_pow_succ_eq ?_ n
  have := PowerSeries.mul_one_sub_pow_eq_of_mul_one_sub_sq_pow_eq _ (by lia)
    (poincareSeries_residueField_mul_one_sub_sq_pow_eq R h (c + 1) hc)
  rwa [← hd, Nat.add_sub_cancel] at this

/-- The complexity of the residue field `k` of a complete intersection ring `R` is the
codimension of `R` ([Avr98, Remark 8.1.1 (2)]: "In that case,
$\operatorname{cx}_R k = r = \operatorname{codim} R$"). -/
theorem complexity_residueField (h : IsCompleteIntersectionRing R) (c : ℕ)
    (hc : ringKrullDim R + c = (maximalIdeal R).spanFinrank) :
    complexity R (ResidueField R) = c := by
  have hP := poincareSeries_residueField_mul_one_sub_sq_pow_eq R h c hc
  cases c with
  | zero => exact complexity_eq_zero_of_poincareSeries_eq (by simpa using hP)
  | succ c =>
    obtain ⟨m, hm⟩ := exists_natCast_eq_ringKrullDim R
    have hle : m + (c + 1) = (maximalIdeal R).spanFinrank := by
      rw [hm] at hc
      exact_mod_cast hc
    exact complexity_eq_succ_of_poincareSeries_mul_one_sub_pow_succ_eq
      (PowerSeries.mul_one_sub_pow_eq_of_mul_one_sub_sq_pow_eq _ (by lia) hP)

/-- **Lemma 2.1** (`lem:gulliksen`), the direction "only if": the Betti numbers of the residue
field of a complete intersection ring have polynomial growth.

Source statement: "A Noetherian local ring $R$ with residue field $\kappa$ is a complete
intersection if, and only if, the Betti numbers of $\kappa$ over $R$ have polynomial growth."
The statement here is the implication from left to right; "complete intersection" is AxiomMath's
`LocalCompleteIntersection.IsCompleteIntersectionRing` (Stacks 09Q3), the Betti numbers are
`IsLocalRing.bettiNumber` and polynomial growth is `HasPolynomialGrowth`. -/
@[paper Lan26l "lem:gulliksen" "complete intersection implies polynomial growth"]
theorem hasPolynomialGrowth_bettiNumber_of_isCompleteIntersectionRing
    (R : Type u) [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    (h : IsCompleteIntersectionRing R) :
    HasPolynomialGrowth (bettiNumber R (ResidueField R)) := by
  obtain ⟨c, hc, -⟩ :=
    exists_ringKrullDim_add_eq_and_poincareSeries_residueField_mul_one_sub_sq_pow_eq R h
  rw [← complexity_ne_top_iff_hasPolynomialGrowth, complexity_residueField R h c hc]
  exact ENat.natCast_ne_top c

end LocalCompleteIntersection
