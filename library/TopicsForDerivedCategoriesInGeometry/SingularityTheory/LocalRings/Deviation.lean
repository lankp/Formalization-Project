/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.PowerSeries.ProductExponents
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberBaseChange
public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.LocalRings.BettiNumberSquareZero

/-!
# The deviations of a local ring

The deviations $\varepsilon_n(R)$ of a local ring `R` with residue field `k` are the exponents in
the product decomposition
$$P^R_k(t)=\prod_{i\ge1}
  \frac{(1+t^{2i-1})^{\varepsilon_{2i-1}(R)}}{(1-t^{2i})^{\varepsilon_{2i}(R)}}$$
of the Poincaré series of `k`.

## Main definitions

* `IsLocalRing.deviation R n`: the deviation $\varepsilon_n(R)$.

## Main results

* `IsLocalRing.deviation_eq_of_forall_X_pow_dvd`: the deviations are determined by the product
  decomposition.
* `IsLocalRing.deviation_adicCompletion`: the deviations of a Noetherian local ring are those of its
  completion.

## Implementation notes

The numbering is that of [Avr98]; [Gul71] and [Gul80] write $\varepsilon_{n-1}(R)$ for
$\varepsilon_n(R)$, and [Gul80] also $e_n$.

## References

* [Avr98] L. L. Avramov, *Infinite free resolutions*, Section 7.1.

## Tags

deviations, Betti number, Poincaré series
-/

@[expose] public section

universe u

open PowerSeries

namespace IsLocalRing

variable (R : Type u) [CommRing R] [IsLocalRing R]

/-- The `n`-th deviation $\varepsilon_n(R)$ of a local ring `R`: the exponent $e_n$ in the product
decomposition of the Poincaré series of the residue field ([Avr98, Remark 7.1.1]). -/
noncomputable def deviation (n : ℕ) : ℤ :=
  productExponent (poincareSeries R (ResidueField R)) n

/-- The deviations are the exponents of the Poincaré series of the residue field. -/
theorem deviation_eq_productExponent (n : ℕ) :
    deviation R n = productExponent (poincareSeries R (ResidueField R)) n :=
  rfl

/-- The Poincaré series of the residue field has constant coefficient `1`. -/
@[simp]
theorem constantCoeff_poincareSeries_residueField :
    constantCoeff (poincareSeries R (ResidueField R)) = 1 := by
  rw [← coeff_zero_eq_constantCoeff_apply, coeff_poincareSeries,
    bettiNumber_eq_of_length_eq (m := 1) (length_ext_zero_residueField.trans Nat.cast_one.symm),
    Nat.cast_one]

/-- The deviation $\varepsilon_0(R)$, which does not occur in the product decomposition, is zero by
convention. -/
@[simp]
theorem deviation_zero : deviation R 0 = 0 := productExponent_zero _

/-- The Poincaré series of the residue field is congruent modulo $t^{n+1}$ to the product of the
factors with $h\le n$, with the deviations as exponents. -/
theorem X_pow_dvd_poincareSeries_sub_partialProduct (n : ℕ) :
    (X : ℤ⟦X⟧) ^ (n + 1) ∣
      poincareSeries R (ResidueField R) - partialProduct (deviation R) n :=
  X_pow_dvd_sub_partialProduct_productExponent (constantCoeff_poincareSeries_residueField R) n

variable {R} in
/-- The deviations are determined by the product decomposition. -/
theorem deviation_eq_of_forall_X_pow_dvd {e : ℕ → ℤ}
    (h : ∀ n, (X : ℤ⟦X⟧) ^ (n + 1) ∣ poincareSeries R (ResidueField R) - partialProduct e n)
    {n : ℕ} (hn : n ≠ 0) : deviation R n = e n :=
  (eq_productExponent_of_forall_X_pow_dvd h hn).symm

/-- **[Avr98, Remark 7.1.2].** The deviations of a Noetherian local ring are those of its
completion.

Source statement: "The equality $P^R_k(t)=P^{\widehat R}_k(t)$ and the uniqueness of the product
decomposition show that $\varepsilon_n(R)=\varepsilon_n(\widehat R)$ for all $n$." -/
@[paper Avr98 "7.1.2"]
theorem deviation_adicCompletion [IsNoetherianRing R] (n : ℕ) :
    deviation (AdicCompletion (maximalIdeal R) R) n = deviation R n := by
  rw [deviation, poincareSeries_adicCompletion, deviation]

end IsLocalRing
