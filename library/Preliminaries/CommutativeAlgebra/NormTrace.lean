/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/NormTrace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
import Preliminaries.CommutativeAlgebra.Ideal.Quotient.Operations
import Mathlib.LinearAlgebra.Charpoly.Basic
import Mathlib.RingTheory.AdjoinRoot

/-! # Norm and trace -/

@[expose] public section

open LinearMap (mul)
open Polynomial TensorProduct Algebra Module Matrix Finset
open Algebra.TensorProduct hiding mul

section Lemmas

/-- The `n`-th coefficient of an integer scalar multiple `i • p` is `i` times the `n`-th
coefficient of `p`. -/
@[simp] theorem Polynomial.coeff_zsmul {R : Type*} [Ring R] (i : ℤ) (p : R[X]) (n : ℕ) :
    (i • p).coeff n = i • p.coeff n := rfl

end Lemmas
