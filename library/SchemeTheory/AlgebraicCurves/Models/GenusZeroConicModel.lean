/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/Models/GenusZeroConicModel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import SchemeTheory.AlgebraicCurves.Models.SplitConic
import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceDimension
import Preliminaries.Topology.Dimension.LocalKrullDim

/-!
# The dimension of a conic over a field

Let $k$ be a field and $a \in k$.  The conic $V(T_1T_2 - aT_0^2) \subseteq \mathbb{P}^2_k$ is
covered by three charts, each a hypersurface in the affine plane.  Hence it has dimension one.

## Main results

* `DCAG.Models.GenusZero.topologicalKrullDim_conicScheme`: $\dim V(T_1T_2 - aT_0^2) = 1$.

## References

* [Stacks Project, Tag 0CA0](https://stacks.math.columbia.edu/tag/0CA0)
* [Stacks Project, Tag 00OQ](https://stacks.math.columbia.edu/tag/00OQ)
-/

public section

open AlgebraicGeometry MvPolynomial TopologicalSpace

universe u

namespace DCAG.Models.GenusZero

variable {k : Type u} [Field k] (a : k)

/-- No dehomogenization of $T_1T_2 - aT_0^2$ is a unit: each has a zero in $k^2$. -/
private theorem not_isUnit_dehomCoeff_conicEquation (l : Fin 3) :
    ¬ IsUnit (DCAG.ProjectiveChart.dehomCoeff k l (conicEquation a)) := by
  intro h
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  · simpa [dehomCoeff_conicEquation_zero, nodalEquation_def] using h.map (eval ![1, a])
  · simpa [dehomCoeff_conicEquation_one] using h.map (eval ![0, 0])
  · simpa [dehomCoeff_conicEquation_two] using h.map (eval ![0, 0])

/-- Each chart of the conic $V(T_1T_2 - aT_0^2)$ over a field has dimension one. -/
private theorem topologicalKrullDim_chart_conicScheme (l : Fin 3) :
    topologicalKrullDim (PlaneCurveModel.chart (conicEquation a) (isHomogeneous_conicEquation a) l :
      Set (conicScheme a)) = 1 := by
  have hU := PlaneCurveModel.isAffineOpen_chart (conicEquation a) (isHomogeneous_conicEquation a) l
  refine (IsHomeomorph.topologicalKrullDim_eq _
    hU.isoSpec.hom.homeomorph.isHomeomorph).trans ?_
  refine (PrimeSpectrum.topologicalKrullDim_eq_ringKrullDim _).trans ?_
  rw [← ringKrullDim_eq_of_ringEquiv (PlaneCurveModel.chartEquivOfDvd (conicEquation a)
      (isHomogeneous_conicEquation a) 0 (conicEquation_dvd_of_dvd_X_zero_mul a) l),
    DCAG.MvPolynomial.ringKrullDim_quotient_span_singleton k (Fin 2) (n := 1) (by simp) _
      (dehomCoeff_conicEquation_ne_zero a l) (not_isUnit_dehomCoeff_conicEquation a l),
    Nat.cast_one]

/-- The conic $V(T_1T_2 - aT_0^2)$ over a field has dimension one. -/
theorem topologicalKrullDim_conicScheme : topologicalKrullDim (conicScheme a) = 1 := by
  refine le_antisymm ?_ ((topologicalKrullDim_chart_conicScheme a 0).symm.le.trans
    (topologicalKrullDim_subspace_le (conicScheme a) _))
  rw [topologicalKrullDim_eq_iSup_topologicalKrullDimAt]
  refine iSup_le fun x ↦ ?_
  obtain ⟨l, hx⟩ := Opens.mem_iSup.1 ((PlaneCurveModel.iSup_chart_eq_top (conicEquation a)
    (isHomogeneous_conicEquation a)).symm ▸ Opens.mem_top x)
  exact (topologicalKrullDimAt_le_of_isOpen (PlaneCurveModel.chart _ _ l).2 hx).trans
    (topologicalKrullDim_chart_conicScheme a l).le

end DCAG.Models.GenusZero

end
