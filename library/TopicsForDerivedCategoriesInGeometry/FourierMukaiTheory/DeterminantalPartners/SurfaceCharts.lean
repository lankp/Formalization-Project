/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.CompleteIntersection.Normal
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.LocalCohomology.ImprovingCoherentModules.ImprovementExistenceCounterexample
import Preliminaries.CommutativeAlgebra.RegularLocalRing.Hypersurface
import Preliminaries.CommutativeAlgebra.Serre.Criterion
import SchemeTheory.Varieties.JacobianCriterion

/-!
# Charts of a normal and of a non-normal surface

Let $k$ be a field.  This file considers the surface in affine four-space given by
$s_0 t = s_1^2 + s_2^2$ and $s_1 t = -s_0^2$, and the surface in affine three-space given by
$s_2^2 = (t^3 - 1) s_1^2$.

At the points with $s_0 = 0$ and $t \neq 0$ the first surface is regular by the Jacobian criterion.
If it has dimension two, then it is a complete intersection.

The local ring of the second surface at the generic point of the line $s_1 = s_2 = 0$ has dimension
one and is not regular, so that the surface is not normal.

## Main results

* `DCAG.DeterminantalPartners.isRegularLocalRing_of_X_three_notMem`
* `DCAG.DeterminantalPartners.exists_height_eq_one_and_not_isRegularLocalRing`
* `DCAG.DeterminantalPartners.not_isNormalRing_quotient`

## Tags

normal ring, Jacobian criterion, Serre's criterion
-/

public section

open MvPolynomial

universe u

namespace DCAG.DeterminantalPartners

variable {k : Type u} [Field k]

variable (k) in
/-- The equations $s_0 t = s_1^2 + s_2^2$ and $s_1 t = -s_0^2$ in the variables
$s_0, s_1, s_2, t$. -/
noncomputable abbrev singularChartEquation : Fin 2 → MvPolynomial (Fin 4) k :=
  ![X 0 * X 3 - (X 1 ^ 2 + X 2 ^ 2), X 1 * X 3 + X 0 ^ 2]

/-- The surface $s_0 t = s_1^2 + s_2^2$, $s_1 t = -s_0^2$ is regular at the points with $s_0 = 0$
and $t \neq 0$: there the minor of the Jacobian matrix for $s_0$ and $s_1$ is $t^2$. -/
theorem isRegularLocalRing_of_X_three_notMem
    {q : Ideal (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range (singularChartEquation k)))}
    [q.IsPrime] (h₀ : Ideal.Quotient.mk _ (X 0) ∈ q) (h₃ : Ideal.Quotient.mk _ (X 3) ∉ q) :
    IsRegularLocalRing (Localization.AtPrime q) := by
  refine isRegularLocalRing_localization_of_det_pderiv_notMem _ ![0, 1]
    (by intro i j; fin_cases i <;> fin_cases j <;> simp) q fun h ↦ h₃ ?_
  have hm : (Matrix.of fun i j ↦ pderiv ((![0, 1] : Fin 2 → Fin 4) i)
      (singularChartEquation k j)).det = X 3 ^ 2 + 4 * X 1 * X 0 := by
    simp [Matrix.det_fin_two, pderiv_X]
    ring
  rw [hm, map_add, map_mul, map_pow] at h
  exact Ideal.IsPrime.mem_of_pow_mem ‹_› 2 ((q.add_mem_iff_left (q.mul_mem_left _ h₀)).1 h)

/-- The surface $s_0 t = s_1^2 + s_2^2$, $s_1 t = -s_0^2$ is a complete intersection if it has
dimension two. -/
theorem isLocalCompleteIntersection_quotient (hd : ringKrullDim
      (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range (singularChartEquation k))) = 2) :
    IsLocalCompleteIntersection k
      (MvPolynomial (Fin 4) k ⧸ Ideal.span (Set.range (singularChartEquation k))) := by
  refine IsGlobalCompleteIntersection.isLocalCompleteIntersection
    (.inr ⟨4, 2, singularChartEquation k, .refl, by norm_num, ?_⟩)
  rw [hd]
  rfl

variable (k) in
/-- The equation $s_2^2 = (t^3 - 1) s_1^2$ in the variables $s_2, t, s_1$. -/
noncomputable abbrev nonNormalChartEquation : MvPolynomial (Fin 3) k :=
  -X 0 ^ 2 + (X 1 ^ 3 - 1) * X 2 ^ 2

variable (k) in
/-- **The local ring of the surface $s_2^2 = (t^3 - 1) s_1^2$ at the generic point of the line
$s_1 = s_2 = 0$ has dimension one and is not regular.**  It is the quotient of the localization of
the polynomial ring at $(s_1, s_2)$, a regular local ring of dimension two, by a nonzero element of
the square of the maximal ideal. -/
theorem exists_height_eq_one_and_not_isRegularLocalRing :
    ∃ (q : Ideal (MvPolynomial (Fin 3) k ⧸ Ideal.span {nonNormalChartEquation k}))
      (_ : q.IsPrime), q.height = 1 ∧ ¬ IsRegularLocalRing (Localization.AtPrime q) := by
  let P : Ideal (MvPolynomial (Fin 3) k) := Ideal.span (X '' (({0, 2} : Finset (Fin 3)) : Set _))
  have : P.IsPrime := DCAG.Examples.HironakaConicIntersection.isPrime_span_image_X k _
  have hX (i : Fin 3) (hi : i ∈ ({0, 2} : Finset (Fin 3))) : (X i : MvPolynomial _ k) ∈ P :=
    Ideal.subset_span ⟨i, hi, rfl⟩
  have hP : nonNormalChartEquation k ∈ P ^ 2 :=
    add_mem (neg_mem (Ideal.pow_mem_pow (hX 0 (by decide)) 2))
      (Ideal.mul_mem_left _ _ (Ideal.pow_mem_pow (hX 2 (by decide)) 2))
  let A := Localization.AtPrime P
  let f := algebraMap _ A (nonNormalChartEquation k)
  have hf : f ∈ IsLocalRing.maximalIdeal A ^ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P A, ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hP
  have hf' : f ∈ IsLocalRing.maximalIdeal A := Ideal.pow_le_self two_ne_zero hf
  have h0 : f ≠ 0 := fun h ↦ by
    have h1 := (IsLocalization.injective A P.primeCompl_le_nonZeroDivisors)
      (h.trans (map_zero _).symm)
    simpa using congrArg (eval ![(1 : k), 0, 0]) h1
  have : IsRegularRing (MvPolynomial (Fin 3) k) := inferInstance
  have hd := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_nonZeroDivisors
    (mem_nonZeroDivisors_of_ne_zero h0) hf'
  obtain ⟨q, hq, -, ⟨e⟩⟩ :=
    P.exists_localization_quotient_ringEquiv (Ideal.pow_le_self two_ne_zero hP)
  refine ⟨q, hq, ?_, fun h ↦ (IsRegularLocalRing.quotient_span_singleton_iff hf' h0).1
    (.of_ringEquiv e) hf⟩
  rw [← ringKrullDim_eq_of_ringEquiv e, IsLocalization.AtPrime.ringKrullDim_eq_height q,
    IsLocalization.AtPrime.ringKrullDim_eq_height P,
    DCAG.ImprovementCounterexample.height_span_image_X] at hd
  exact WithTop.add_right_cancel ENat.one_ne_top (WithBot.coe_injective hd)

variable (k) in
/-- **The surface $s_2^2 = (t^3 - 1) s_1^2$ is not normal**, since a normal ring is regular in
codimension one ([Stacks, Tag 031S]). -/
theorem not_isNormalRing_quotient :
    ¬ IsNormalRing (MvPolynomial (Fin 3) k ⧸ Ideal.span {nonNormalChartEquation k}) := by
  intro h
  obtain ⟨q, _, hq, hr⟩ := exists_height_eq_one_and_not_isRegularLocalRing k
  exact hr ((isDomain_and_isIntegrallyClosed_atPrime_iff_isRegularLocalRing_and_min_two_le_depth.1
    h).1 q hq.le)

end DCAG.DeterminantalPartners
