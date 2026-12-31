/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/HilbertFunction/PolynomialQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic

/-!
# The Hilbert function of a quotient of a polynomial ring

## Main definitions

* `hilbertFunction I`: the Hilbert function `n ↦ dim_k (S/I)_n` for a homogeneous ideal `I` of
  `S = k[X_1, …, X_d]`.
-/

@[expose] public section

universe u

namespace DCAG.HilbertFunction.PolynomialQuotient

/-- The grading of a polynomial ring by the total degree. See also [EGA, 0 15.1.1]. -/
noncomputable instance instGradedAlgebra (k : Type*) [Field k] (d : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin d) k) :=
  MvPolynomial.gradedAlgebra

variable {k : Type*} [Field k] {d : ℕ}

/-- The degree-`n` graded piece of `S = k[X_1, …, X_d]`: the `k`-vector space of homogeneous
polynomials of degree `n`. -/
noncomputable def gradedPieceS (k : Type*) [Field k] (d : ℕ) (n : ℕ) :
    Submodule k (MvPolynomial (Fin d) k) :=
  MvPolynomial.homogeneousSubmodule (Fin d) k n

/-- The part of degree `n` of an ideal `I` of a polynomial ring: the intersection with the
homogeneous polynomials of degree `n`. -/
noncomputable def gradedPieceI (I : Ideal (MvPolynomial (Fin d) k)) (n : ℕ) :
    Submodule k (MvPolynomial (Fin d) k) :=
  (I.restrictScalars k) ⊓ gradedPieceS k d n

/-- The Hilbert function `n ↦ dim_k (S/I)_n = dim_k S_n - dim_k I_n` of the quotient by a
homogeneous ideal `I`. -/
noncomputable def hilbertFunction (I : Ideal (MvPolynomial (Fin d) k)) (n : ℕ) : ℕ :=
  Module.finrank k (gradedPieceS k d n) - Module.finrank k (gradedPieceI I n)

end DCAG.HilbertFunction.PolynomialQuotient
