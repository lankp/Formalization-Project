/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.RegularShiftedInvertible
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ConductorCriterion

/-!
# The conductor criterion: discrete valuation rings

A discrete valuation ring `R` with `ω = R` satisfies the hypotheses of Lemma 4.14 (2).

## Main results

* `DCAG.Examples.range_evalOne_eq_span_nonVacuity`: non-vacuity of Lemma 4.14.
-/

public section

universe u

namespace DCAG.Examples

open _root_.CategoryTheory

attribute [local instance] HasDerivedCategory.standard

/-- **Non-vacuity of Lemma 4.14** (`lem:conductor`): for a discrete valuation ring `R`
with fraction field `K`, the module `ω = R` and the prime `𝔭 = 0`, all hypotheses of both parts
hold. -/
theorem range_evalOne_eq_span_nonVacuity (R : Type u) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K] :
    ringKrullDim R = 1 ∧
      Dualizing.IsDualizingComplex
        ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) ∧
      IsLocalization.AtPrime K (⊥ : Ideal R) ∧
      IsLocalizedModule (⊥ : Ideal R).primeCompl (Algebra.linearMap R K) ∧
      (LinearMap.range (integralClosure.evalOne K (Algebra.linearMap R K)) : Set K) =
        Submodule.span (integralClosure R K) (LinearMap.range (Algebra.linearMap R K) : Set K) := by
  have hc : (⊥ : Ideal R).primeCompl = nonZeroDivisors R := by
    ext x
    simp [Ideal.primeCompl, mem_nonZeroDivisors_iff_ne_zero]
  have hloc : IsLocalization.AtPrime K (⊥ : Ideal R) := by
    rw [IsLocalization.AtPrime, hc]
    infer_instance
  refine ⟨IsPrincipalIdealRing.ringKrullDim_eq_one R (IsDiscreteValuationRing.not_isField R), ?_,
    hloc, inferInstance, ?_⟩
  · exact DCAG.Duality.isDualizingComplex_single_self_of_isRegularRing R 1
      (IsPrincipalIdealRing.ringKrullDim_eq_one R (IsDiscreteValuationRing.not_isField R)).le
  · let l := Algebra.linearMap R K
    refine Set.Subset.antisymm (fun x hx ↦
      Submodule.subset_span (integralClosure.range_evalOne_le l hx)) fun x hx ↦ ?_
    have hbij : Function.Bijective (Algebra.linearMap R (integralClosure R K)) := by
      refine ⟨fun a b h ↦ IsFractionRing.injective R K (congrArg Subtype.val h), fun c ↦ ?_⟩
      obtain ⟨r, hr⟩ := IsIntegrallyClosed.isIntegral_iff.mp c.2
      exact ⟨r, Subtype.ext hr⟩
    let e := LinearEquiv.ofBijective _ hbij
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨r, rfl⟩ := hx
      refine ⟨r • e.symm.toLinearMap, ?_⟩
      have h1 : e.symm 1 = 1 := e.injective (by simp [e])
      simp [integralClosure.evalOne_apply, h1, Algebra.smul_def]
    | zero => exact Submodule.zero_mem _
    | add x y _ _ hx hy => exact Submodule.add_mem _ hx hy
    | smul c x _ hx => exact integralClosure.smul_mem_range_evalOne (⊥ : Ideal R) l c hx

end DCAG.Examples
