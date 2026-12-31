/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/DividedPowers/TateResolution/GradedPolynomial.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DividedPowerAlgebra.TateResolution.EvenVariableDividedPowers.Structure
public import Preliminaries.DividedPowerAlgebra.TateResolution.OddVariable.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.FiniteStage.DirectedColimit

/-!
# Graded algebras of divided power polynomials

A graded algebra with divided powers $A$ is an algebra of divided power polynomials over $P$ if it
is the union of finite stages, each of which arises from a smaller one by adjoining one
homogeneous variable of positive degree.

## Main definitions

* `DividedPowers.TateResolution.GradedDividedPowerPolynomial`: a set of variables for $A$ over $P$.

## Implementation notes

A stage is a subring, so its $R$-algebra structure is part of the condition on the next stage. It
is the restriction of the structure of $A$.

## References

* [Stacks Project, Tag 09PH](https://stacks.math.columbia.edu/tag/09PH)
* [Stacks Project, Tag 09PI](https://stacks.math.columbia.edu/tag/09PI)
* [Stacks Project, Tag 09PN](https://stacks.math.columbia.edu/tag/09PN)
-/

@[expose] public section

namespace DividedPowers.TateResolution

universe u v w z

open EvenVariableAlgebra in
/-- A set of variables that makes $A$ an algebra of divided power polynomials over $P$: the
coefficients have degree zero, the variables positive degrees, and $A$ is the union of successive
extensions by one odd or even variable. -/
structure GradedDividedPowerPolynomial
    {R : Type u} {P : Type v} {A : Type w}
    [CommRing R] [Ring P] [Algebra R P] [Ring A] [Algebra R A]
    (Aᵢ : ℕ → Submodule R A) [GradedAlgebra Aᵢ]
    [IsStrictlyGradedComm Aᵢ] (γ : DividedPowerStructure Aᵢ)
    (ι : P →ₐ[R] A) where
  /-- The variables of degree `n + 1`. -/
  indices : ℕ → Type w
  /-- The variables as elements of the algebra. -/
  generator : (Σ n : ℕ, indices n) → A
  /-- A variable is homogeneous of its degree. -/
  generator_mem : ∀ j, generator j ∈ Aᵢ (j.1 + 1)
  /-- The coefficients have degree zero. -/
  coefficient_mem : ∀ p : P, ι p ∈ Aᵢ 0
  /-- The coefficients embed into the algebra. -/
  coefficient_injective : Function.Injective ι
  /-- Every element lies in a finite stage. -/
  finite_support : ∀ x : A, ∃ S : Finset (Σ n : ℕ, indices n),
    x ∈ finiteVariableStage γ ι generator S
  /-- A stage with one more variable is the extension of the stage by one odd or even variable,
  with its grading and divided powers. -/
  successor : ∀ (S : Finset (Σ n : ℕ, indices n))
      (j : Σ n : ℕ, indices n), j ∉ S →
      let d := j.1 + 1
      letI : DecidableEq (Σ n : ℕ, indices n) := Classical.decEq _
      ∃ (aS : Algebra R (finiteVariableStage γ ι generator S)),
        letI : Algebra R (finiteVariableStage γ ι generator S) := aS
        (∀ r : R,
          (algebraMap R (finiteVariableStage γ ι generator S) r : A) = algebraMap R A r) ∧
        ∃ (Sᵢ : ℕ → Submodule R (finiteVariableStage γ ι generator S))
          (gS : GradedAlgebra Sᵢ),
          letI : GradedAlgebra Sᵢ := gS
          ∃ (cS : IsStrictlyGradedComm Sᵢ),
            letI : IsStrictlyGradedComm Sᵢ := cS
            ∃ δS : DividedPowerStructure Sᵢ,
              (∀ (n : ℕ) (b : finiteVariableStage γ ι generator S),
                b ∈ positiveEvenPart Sᵢ →
                  (δS.dpow n b : A) = γ.dpow n (b : A)) ∧
              (∀ hodd : Odd d,
                ∃ e : OddVariableExtension Sᵢ d ≃+*
                    finiteVariableStage γ ι generator (insert j S),
                  (∀ b : finiteVariableStage γ ι generator S,
                    ((e (OddVariableExtension.inclusion
                      Sᵢ d b) : finiteVariableStage γ ι generator (insert j S)) : A) = b) ∧
                  ((e (OddVariableExtension.generator
                    Sᵢ d) : finiteVariableStage γ ι generator (insert j S)) : A) = generator j ∧
                  (∀ (m : ℕ) (x : OddVariableExtension Sᵢ d),
                    x ∈ OddVariableExtension.grade Sᵢ d m ↔ (e x : A) ∈ Aᵢ m) ∧
                  (∀ (n : ℕ) (x : OddVariableExtension Sᵢ d),
                    x ∈ positiveEvenPart (OddVariableExtension.grade Sᵢ d) →
                    γ.dpow n (e x : A) =
                      (e ((oddVariableDividedPowerStructure
                        Sᵢ δS d (Nat.zero_lt_succ j.1) hodd).dpow n x) : A))) ∧
              (∀ heven : Even d,
                letI : Fact (Even d) := ⟨heven⟩
                ∃ e : EvenVariableAlgebra (finiteVariableStage γ ι generator S) ≃+*
                    finiteVariableStage γ ι generator (insert j S),
                  (∀ b : finiteVariableStage γ ι generator S,
                    ((e (coeffEmbedding
                      b) : finiteVariableStage γ ι generator (insert j S)) : A) = b) ∧
                  ((e (monomial
                    1 1) : finiteVariableStage γ ι generator (insert j S)) : A) = generator j ∧
                  (∀ (m : ℕ)
                    (x : EvenVariableAlgebra (finiteVariableStage γ ι generator S)),
                    x ∈ EvenVariableAlgebra.grade Sᵢ d m ↔ (e x : A) ∈ Aᵢ m) ∧
                  (∀ (n : ℕ)
                    (x : EvenVariableAlgebra (finiteVariableStage γ ι generator S)),
                    x ∈ positiveEvenPart (EvenVariableAlgebra.grade Sᵢ d) →
                    γ.dpow n (e x : A) =
                      (e ((evenVariableDividedPowerStructure d
                        (Nat.zero_lt_succ j.1) δS).dpow n x) : A)))

end DividedPowers.TateResolution
