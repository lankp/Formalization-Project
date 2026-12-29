/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Idempotents/Lifting.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.IntegralClosure.Algebra.Ideal
public import Mathlib.RingTheory.Jacobson.Ideal
public import Mathlib.Tactic.LinearCombination
public import Preliminaries.CommutativeAlgebra.Matrix.CommSemiring
import Preliminaries.Tags.EgaSgaAttribute

@[expose] public section

/-!
# Lifting idempotents along an integral ring map

Stacks Tag 09XG, Lemma 15.9.9.

Let `A` be a commutative ring, `I ⊆ A` an ideal, and `A → B` an integral ring map
(so `B` is a commutative `A`-algebra and `Algebra.IsIntegral A B` holds). Let `b ∈ B`
be such that its image `b̄ ∈ B / IB` is idempotent, i.e. `b̄ ^ 2 = b̄` in `B / IB`.
Then there exist an integer `d ≥ 1` and a monic polynomial `f ∈ A[X]` such that:

1. `f(b) = 0` in `B` (i.e. `Polynomial.aeval b f = 0`), and
2. `f mod I = X ^ d * (X - 1) ^ d` in `(A / I)[X]`.

Here `X ^ d * (X - 1) ^ d` denotes the polynomial `X ^ d * (X - 1) ^ d` over `A / I`,
where `X` is the indeterminate and `1` is the multiplicative identity of `A / I`.
-/

/-!
## Notation and conventions

* `A` is a commutative ring and `I ⊆ A` is an ideal.
* `A → B` is a ring homomorphism making `B` a commutative `A`-algebra
  (`algebraMap A B`); for `f ∈ A[X]` we write `f(b)` for `Polynomial.aeval b f`.
* `IB` denotes the extension `Ideal.map (algebraMap A B) I` of `I` along `A → B`,
  and the quotient `B / IB` is the corresponding quotient ring.
* `f mod I` denotes the image of `f` under the coefficientwise reduction map
  `A[X] → (A / I)[X]`, namely `Polynomial.map (algebraMap A (A ⧸ I))`.
* A polynomial `f ∈ A[X]` is monic (`Polynomial.Monic`) if its leading coefficient
  is `1`.

"`b` maps to an idempotent in `B / IB`", i.e. `b̄ ^ 2 = b̄`, is equivalent (and we use
this form below) to the membership `b ^ 2 - b ∈ Ideal.map (algebraMap A B) I`.

The only nontrivial cited input is Stacks Tag 00H5, available in Mathlib as
`Polynomial.exists_monic_aeval_eq_zero_forall_mem_of_mem_map`.
-/

open Polynomial

/-!
## Idempotents modulo an ideal
-/

/-- **Definition 3 (Jacobson radical, containment).** The Jacobson radical of
`A` is `(⊥ : Ideal A).jacobson`, the intersection of all maximal ideals. An
ideal `I` is *contained in the Jacobson radical* if `I ≤ (⊥ : Ideal A).jacobson`.
-/
def IsContainedInJacobson {A : Type*} [CommRing A] (I : Ideal A) : Prop :=
  I ≤ (⊥ : Ideal A).jacobson
