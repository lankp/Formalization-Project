/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Spectrum/Image.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic

/-!
# Polynomials with given roots

Let `R` be a commutative ring and, for every variable `T_i` of `R[T_1, …, T_n]`, let `α_{ij}` be
finitely many elements of `R`. A ring homomorphism from `R[T_1, …, T_n]` to a domain that kills the
polynomials `P_i = ∏_j (T_i - α_{ij})` sends each `T_i` to the image of some `α_{ij}`.

## Main results

* `DCAG.Spectrum.PolynomialQuotientImage.exists_eq_of_factoredPoly_eq_zero`: the statement above.

## References

* [Stacks Project, Tag 0532](https://stacks.math.columbia.edu/tag/0532)
-/

@[expose] public section

open MvPolynomial

namespace DCAG.Spectrum.PolynomialQuotientImage

variable {R : Type*} [CommRing R] {n : ℕ} (d : Fin n → ℕ)
  (α : (i : Fin n) → Fin (d i) → R)

/-- The polynomial `P_i = ∏_j (T_i - α_{ij})` of `R[T_1, …, T_n]`. -/
noncomputable def factoredPoly (i : Fin n) : MvPolynomial (Fin n) R :=
  ∏ j : Fin (d i), (X i - C (α i j))

/-- The polynomial `P_i` is `∏_j (T_i - α_{ij})`. -/
theorem factoredPoly_def (i : Fin n) :
    factoredPoly d α i = ∏ j : Fin (d i), (X i - C (α i j)) := rfl

/-- A ring homomorphism to a domain that kills every `P_i = ∏_j (T_i - α_{ij})` sends `T_i` to the
image of one of the `α_{ij}`. -/
theorem exists_eq_of_factoredPoly_eq_zero {A : Type*} [CommRing A] [IsDomain A]
    (φ : MvPolynomial (Fin n) R →+* A) (hφ : ∀ i, φ (factoredPoly d α i) = 0) (i : Fin n) :
    ∃ j : Fin (d i), φ (C (α i j)) = φ (X i) := by
  have hp : ∏ j : Fin (d i), (φ (X i) - φ (C (α i j))) = 0 := by
    have := hφ i
    rw [factoredPoly_def, map_prod] at this
    simpa only [map_sub] using this
  obtain ⟨j, -, hj⟩ := (Finset.prod_eq_zero_iff
    (s := (Finset.univ : Finset (Fin (d i))))
    (f := fun j ↦ φ (X i) - φ (C (α i j)))).mp hp
  exact ⟨j, (eq_of_sub_eq_zero hj).symm⟩

end DCAG.Spectrum.PolynomialQuotientImage
