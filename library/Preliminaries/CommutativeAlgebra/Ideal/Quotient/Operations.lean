/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/RingTheory/Ideal/Quotient/Operations.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Mathlib.RingTheory.Ideal.Quotient.Operations
import Preliminaries.Tags.StacksAttribute

/-! # Operations on quotients by ideals -/

-- `R/(I₁ ⋯ I_r) ≅ R/I₁ × … × R/I_r` for pairwise comaximal ideals. Mathlib states it for any
-- `Finite` index type and for the intersection `⨅`, which is the product by
-- `Ideal.prod_eq_iInf_of_pairwise_isCoprime`.
add_to_stacks 00DT "(1)" Ideal.quotientInfRingEquivPiQuotient

@[expose] public section

/-- The isomorphism `(A ⧸ ker f) ≃ₐ range f` sends the class of `x : A` to `f x`. -/
@[simp] theorem Ideal.quotientKerEquivRange_mk
    {R A B : Type*} [CommSemiring R] [Ring A] [Semiring B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B) (x : A) : Ideal.quotientKerEquivRange f x = f x := rfl
