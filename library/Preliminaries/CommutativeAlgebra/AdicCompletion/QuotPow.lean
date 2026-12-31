/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/AdicCompletion/QuotPow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.Completeness

/-!
# The quotients of an adic completion along a finitely generated ideal

Let `I` be a finitely generated ideal of `R`, and `M^∧` the `I`-adic completion of an `R`-module
`M`.

## Main definitions

* `AdicCompletion.quotPowSMulTopEquiv`: the isomorphism `M^∧/IⁿM^∧ ≃ M/IⁿM` induced by the
  projection.

## Main results

* `AdicCompletion.bijective_liftQ_eval`: the map `M^∧/IⁿM^∧ → M/IⁿM` is bijective.

## References

* [StackProject 05GG](https://stacks.math.columbia.edu/tag/05GG), which attributes the lemma to
  Matlis, Theorem 15, and the proof sketched above to Bjorn Poonen

## Tags

adic completion, complete, finitely generated ideal
-/

@[expose] public section

namespace AdicCompletion

/-- The content of the concluding "in particular": for a finitely generated ideal
`I` of a ring `R` and an `R`-module `M`, the map that the projection `M^∧ → M/IⁿM` out of the
`I`-adic completion induces on `M^∧/IⁿM^∧` is bijective. -/
theorem bijective_liftQ_eval {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    Function.Bijective
      ((I ^ n • ⊤ : Submodule R (AdicCompletion I M)).liftQ (eval I M n)
        (pow_smul_top_le_ker_eval I n)) := by
  refine ⟨LinearMap.ker_eq_bot.mp (Submodule.ker_liftQ_eq_bot _ _ _
    (pow_smul_top_eq_ker_eval hI).ge), fun y ↦ ?_⟩
  obtain ⟨x, rfl⟩ := eval_surjective I M n y
  exact ⟨Submodule.Quotient.mk x, rfl⟩

/-- For a finitely generated ideal `I`, the projection `M^∧ → M/IⁿM` of the `I`-adic completion
induces an isomorphism `M^∧/IⁿM^∧ ≃ M/IⁿM`. -/
@[stacks 05GG "in particular, `M^∧/IⁿM^∧ ≃ M/IⁿM` as `R`-modules for any `M`, for `I` finitely
generated; at `M = R` this is `R^∧/IⁿR^∧ = R/Iⁿ`"]
noncomputable def quotPowSMulTopEquiv {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) :
    (AdicCompletion I M ⧸ (I ^ n • ⊤ : Submodule R (AdicCompletion I M))) ≃ₗ[R]
      M ⧸ (I ^ n • ⊤ : Submodule R M) :=
  LinearEquiv.ofBijective _ (bijective_liftQ_eval hI M n)

/-- The isomorphism `quotPowSMulTopEquiv` sends the class of `x ∈ M^∧` in `M^∧/IⁿM^∧` to the
`n`-th component `x.val n ∈ M/IⁿM` of `x`. -/
@[simp]
theorem quotPowSMulTopEquiv_mk {R : Type*} [CommRing R] {I : Ideal R} (hI : I.FG)
    (M : Type*) [AddCommGroup M] [Module R M] (n : ℕ) (x : AdicCompletion I M) :
    quotPowSMulTopEquiv hI M n (Submodule.Quotient.mk x) = x.val n :=
  rfl

end AdicCompletion
