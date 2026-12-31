/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveChart/CoefficientAlgebra.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.CohomologyOfSchemes.ChartSectionsLinear

/-!
# The charts of projective space over the base ring

The isomorphisms `R[Y₁, …, Yₙ] ≅ R[T₀, …, Tₙ]_{(Tⱼ)}` and `R[Y₁, …, Yₙ] ≅ Γ(D₊(Tⱼ), 𝒪)` are
compatible with the maps from `R`.

## Main results

* `DCAG.ProjectiveChart.chartRingEquiv_C`
* `DCAG.ProjectiveChart.sectionsChartEquiv_C`

## References

* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

namespace DCAG.ProjectiveChart

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The inverse of `degreeZeroEquiv` is the map from `R` to the degree-zero part of `R[T₀, …, Tₙ]`.
-/
theorem degreeZeroEquiv_symm_eq_algebraMap {n : ℕ} (r : R) :
    (degreeZeroEquiv R n).symm r = algebraMap R (Deg0 R n) r :=
  Subtype.ext (SetLike.GradeZero.coe_algebraMap ..).symm

/-- The isomorphism `R[Y₁, …, Yₙ] ≅ R[T₀, …, Tₙ]_{(Tⱼ)}` is compatible with the maps from `R`. -/
theorem chartRingEquiv_C {n : ℕ} (j : Fin (n + 1)) (r : R) :
    chartRingEquiv R j (MvPolynomial.C r) = algebraMap R (ChartRing R n j) r := by
  rw [chartRingEquiv, RingEquiv.trans_apply, MvPolynomial.mapEquiv_apply, MvPolynomial.map_C]
  simp only [RingEquiv.coe_toRingHom, degreeZeroEquiv_symm_eq_algebraMap]
  change (chartHom R j) (MvPolynomial.C (algebraMap R (Deg0 R n) r)) = _
  exact MvPolynomial.aeval_C _ _

/-- The isomorphism `R[Y₁, …, Yₙ] ≅ Γ(D₊(Tⱼ), 𝒪)` sends a constant `r` to the pullback of `r` along
`ℙⁿ_R ⟶ Spec R`. -/
theorem sectionsChartEquiv_C {n : ℕ} (j : Fin (n + 1)) (r : R) :
    sectionsChartEquiv R j (MvPolynomial.C r) =
      ((DCAG.AlgebraicGeometry.ProjPolyChart.projToSpecCoeff R n).appLE ⊤
          (Proj.basicOpen (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R)
            (MvPolynomial.X j)) le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) := by
  rw [sectionsChartEquiv, RingEquiv.trans_apply, chartRingEquiv_C]
  exact (DCAG.ProjectiveSpace.Cohomology.res_coeffToGlobalSections
    (f := MvPolynomial.X j) r).symm

end DCAG.ProjectiveChart
