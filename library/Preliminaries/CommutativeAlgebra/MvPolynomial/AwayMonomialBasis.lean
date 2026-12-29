/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/MvPolynomial/AwayMonomialBasis.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.MonoidAlgebra.Grading
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Localization.Away.Basic

/-!
# The Laurent monomial basis of a polynomial ring with some variables inverted

Let `R` be a commutative ring and let `f = Tᵟ` be a monomial in `R[Tᵢ]`. This file identifies
the localization `R[Tᵢ][1/f]` with the monoid algebra of `R` on the additive monoid

`exponentMonoid S = {e : ι →₀ ℤ | 0 ≤ e i for every i ∉ S}`,

where `S` is the set of variables occurring in `f`, and reads off the two consequences that
consumers need: `R[Tᵢ][1/f]` is **free over `R` on the Laurent monomials `Tᵉ`** for `e` in that
monoid, and it is **graded by the weight `e`**, the weight-`e` piece being the `R`-line spanned
by `Tᵉ`.

Specialized to `f = T_{i₀} ⋯ T_{i_p}` a product of homogeneous coordinates of `R[T₀, …, Tₙ]`,
this is the `ℤ^{n+1}`-graded monomial basis of

`R[T₀, …, Tₙ, 1/(T_{i₀} ⋯ T_{i_p})]`

used in the proof of [Stacks, Tag 01XT], whose degree parts the Čech computation there is about.

## Implementation notes

The localization is compared with a monoid algebra rather than built by iterating the
one-variable construction `LaurentPolynomial.isLocalization` over the inverted variables,
because Mathlib already knows that a monoid algebra is free on its monoid
(`AddMonoidAlgebra.basis`) and graded by it (`AddMonoidAlgebra.gradeBy.gradedAlgebra`), so both
conclusions are transports along one ring isomorphism. The isomorphism itself is the three
clauses of `IsLocalization`: the comparison map is `Finsupp.mapDomain` along the inclusion of
exponent vectors, hence injective, and the only real content is that multiplying by a high
enough power of the monomial clears denominators (`exists_nsmul_add_eq`).

Mathlib's `MvPolynomial.prod_X_pow_eq_monomial` writes a product of variable powers indexed by
the support of the exponent as a monomial; `prod_X_eq_monomial` below is the form needed here,
a product over an arbitrary index family which may repeat a variable.

The weight piece is indexed by the *ambient* group of exponent vectors rather than by
`exponentMonoid S`, which is what `AddMonoidAlgebra.gradeBy` along `AddSubmonoid.subtype`
provides, so that the index is the weight the source speaks of.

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

end
