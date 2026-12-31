/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPolynomial/AwayMonomialBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Laurent monomials as a basis of a localized polynomial ring

Let `f` be a monomial in `R[Tᵢ]` and let `S` be the set of variables in it. The localization
`R[Tᵢ][1/f]` is the monoid algebra of the exponents `e : ι →₀ ℤ` with `0 ≤ e i` for `i ∉ S`. Hence
it is free over `R` on the Laurent monomials and graded by the exponents.

## References

* [Stacks Project, Tag 01XT](https://stacks.math.columbia.edu/tag/01XT)
-/

@[expose] public noncomputable section

open AddMonoidAlgebra

namespace DCAG.PartialLaurent

section ProdX

variable {σ κ : Type*} (R : Type*) [CommSemiring R]

/-- A product of variables is a monomial. -/
theorem prod_X_eq_monomial (t : Finset κ) (s : κ → σ) :
    (∏ j ∈ t, MvPolynomial.X (s j) : MvPolynomial σ R) =
      MvPolynomial.monomial (∑ j ∈ t, Finsupp.single (s j) 1) 1 := by
  classical
  induction t using Finset.induction with
  | empty => simp
  | insert a u ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      show (MvPolynomial.X (s a) : MvPolynomial σ R) =
        MvPolynomial.monomial (Finsupp.single (s a) 1) 1 from rfl,
      MvPolynomial.monomial_mul_monomial, one_mul]

variable {n r : ℕ}

variable (s : Fin (r + 1) → Fin (n + 1)) (T : Type*) [CommSemiring T]
  [Algebra (MvPolynomial (Fin (n + 1)) R) T]
  [IsLocalization.Away (∏ j, MvPolynomial.X (s j) : MvPolynomial (Fin (n + 1)) R) T]

/-- Inverting a product of coordinates is inverting the corresponding monomial. -/
instance away_prod_X :
    IsLocalization.Away
      (MvPolynomial.monomial (∑ j, Finsupp.single (s j) (1 : ℕ)) (1 : R)) T := by
  rw [← prod_X_eq_monomial R Finset.univ s]
  infer_instance

end ProdX

end DCAG.PartialLaurent
