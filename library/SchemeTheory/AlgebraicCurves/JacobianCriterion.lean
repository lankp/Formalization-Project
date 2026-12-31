/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/JacobianCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Prod
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.MoreOnAlgebra.Matrix.MinorIdeal

/-!
# The ideal of minors of a matrix

The minors of size `r` of a matrix over a commutative ring generate an ideal. It is the same for the
transposed matrix and commutes with ring homomorphisms.

## Main results

* `minorIdeal_transpose`: a matrix and its transpose have the same ideal of minors.
* `minorIdeal_map_matrix`: the ideal of minors commutes with a ring homomorphism.

## References

* [Stacks Project, Tag 07Z7](https://stacks.math.columbia.edu/tag/07Z7)
-/

@[expose] public section

namespace DCAG.Curves

/-! ### Ideals of minors under invertible changes of basis -/

variable {R : Type*} [CommRing R]

/-- Transposing a matrix does not enlarge its ideal of `r × r` minors. -/
private theorem minorIdeal_transpose_le {ι κ : Type*} (A : Matrix ι κ R) (r : ℕ) :
    A.transpose.minorIdeal r ≤ A.minorIdeal r := by
  rw [Matrix.minorIdeal, Ideal.span_le]
  rintro x ⟨f, g, rfl⟩
  exact Ideal.subset_span ⟨g, f, by
    rw [show A.transpose.submatrix f g = (A.submatrix g f).transpose by ext; rfl,
      Matrix.det_transpose]⟩

/-- Transposing a matrix does not change its ideal of `r × r` minors. -/
theorem minorIdeal_transpose {ι κ : Type*} (A : Matrix ι κ R) (r : ℕ) :
    A.transpose.minorIdeal r = A.minorIdeal r :=
  le_antisymm (minorIdeal_transpose_le A r) (by simpa using minorIdeal_transpose_le A.transpose r)

/-- The ideal of minors is compatible with a ring homomorphism: the image of `I_r(A)` under `φ`
is the ideal of `r × r` minors of the matrix of images. This is how a statement about the
Jacobian matrix over `k[[x_1, …, x_n]]` is transported to the quotient `k[[x_1, …, x_n]]/I`. -/
theorem minorIdeal_map_matrix {S : Type*} [CommRing S] (φ : R →+* S) {ι κ : Type*}
    (A : Matrix ι κ R) (r : ℕ) :
    (A.minorIdeal r).map φ = (A.map φ).minorIdeal r := by
  classical
  rw [Matrix.minorIdeal, Matrix.minorIdeal, Ideal.map_span]
  congr 1
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨x, ⟨f, g, rfl⟩, rfl⟩
    refine ⟨f, g, ?_⟩
    rw [RingHom.map_det]
    congr 1
  · rintro ⟨f, g, rfl⟩
    refine ⟨(A.submatrix f g).det, ⟨f, g, rfl⟩, ?_⟩
    rw [RingHom.map_det]
    congr 1

/-! ### Nondegenerate binary quadratic forms

A binary quadratic form `a X² + b X Y + c Y²` over a field is recorded by its coefficient
triple `(a, b, c)`, and a linear form `p X + q Y` by the pair `(p, q)`.
-/

end DCAG.Curves

end
