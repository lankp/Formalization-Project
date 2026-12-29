/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/NodalChart/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Division
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.RingTheory.Polynomial.UniqueFactorization
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Adjoin.Basic

/-!
# The standard nodal chart ring `R[x, y]/(xy - h)`

For a commutative ring `R` and an element `h : R` the *nodal chart ring* is the quotient
`R[x, y]/(xy - h)`. For `R` a discrete valuation ring with uniformizer `π` and `h = πⁿ` this is
the coordinate ring of the standard model of a nodal curve singularity over `R`; `h = 0` gives
the two coordinate axes and `h` a unit gives a smooth affine curve.

An `R`-algebra map out of `R[x, y]/(xy - h)` is the same thing as a pair of elements of the
target whose product is the image of `h`, and this file provides that correspondence together
with the facts about the ring needed to compute with it: it is generated over `R` by the images
of the two coordinates, and for `h ≠ 0` over a unique factorization domain it is a domain,
because `xy - h` is then a prime element of `R[x, y]`.

## Main definitions

* `DCAG.nodalEquation` — the polynomial `xy - h`.

## Implementation notes

The ring is an abbreviation for the quotient of `MvPolynomial (Fin 2) R`, so all of Mathlib's
quotient API applies to it unchanged, and `nodalGen` is the image of `MvPolynomial.X` rather
than a new opaque constant.

Primality of `xy - h` is proved by transporting along `MvPolynomial.finSuccEquiv`, which
presents `R[x, y]` as `(R[y])[x]` with `x ↦ X` and `y ↦ C y`: there `xy - h` is the degree one
polynomial `C y · X + C (-h)`, whose coefficients `y` and `-h` are relatively prime because `y`
is a prime of `R[y]` not dividing the nonzero constant `-h`. Irreducibility then comes from
`Polynomial.irreducible_C_mul_X_add_C` and primality from unique factorization. This is where
the hypothesis `UniqueFactorizationMonoid R` is used; a discrete valuation ring satisfies it.

Nondegeneracy of the coordinates is read off from the `R`-algebra map `nodalChartAwayMap` to the
localization of `R[X]` away from `X`, which sends `x` to `X` and `y` to `h/X`.
-/

@[expose] public noncomputable section

open MvPolynomial

universe u

namespace DCAG

variable {R : Type u} [CommRing R]

/-- The *nodal equation* `xy - h` in the polynomial ring `R[x, y]`. -/
public def nodalEquation (R : Type u) [CommRing R] (h : R) : MvPolynomial (Fin 2) R :=
  X 0 * X 1 - C h

public theorem nodalEquation_def (h : R) :
    nodalEquation R h = X 0 * X 1 - C h := rfl

end DCAG

end
