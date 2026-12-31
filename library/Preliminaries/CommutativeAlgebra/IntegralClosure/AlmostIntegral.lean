/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/IntegralClosure/AlmostIntegral.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.PolynomialAlgebra

/-!
# The algebra structure on polynomial rings

`K[X]` is an algebra over `R[X]` for an `R`-algebra `K`; Mathlib has this as the definition
`Polynomial.algebra`, here it is an instance.
-/

@[expose] public section

/-- The `R[X]`-algebra structure on `K[X]` induced by an `R`-algebra structure on `K`. -/
noncomputable instance polynomialAlgebra (R K : Type*) [CommRing R] [CommRing K]
    [Algebra R K] : Algebra (Polynomial R) (Polynomial K) :=
  Polynomial.algebra R K
