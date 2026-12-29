/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-!
# Polynomials in no variables over a local ring

The ring of polynomials in no variables over a local ring is local, since it is isomorphic to the
ring of coefficients.

## Tags

local ring, multivariate polynomial
-/

@[expose] public section

namespace MvPolynomial

/-- The ring of polynomials in no variables over a local ring is a local ring. -/
instance instIsLocalRingOfIsEmpty {R σ : Type*} [CommRing R] [IsLocalRing R] [IsEmpty σ] :
    IsLocalRing (MvPolynomial σ R) :=
  (isEmptyRingEquiv R σ).symm.isLocalRing

end MvPolynomial
