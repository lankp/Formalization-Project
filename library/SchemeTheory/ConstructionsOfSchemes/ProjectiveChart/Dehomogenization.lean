/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveChart/Dehomogenization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveChart.Basic
public import SchemeTheory.Divisors.ProjectiveSpace.IdealSheafOfHypersurface

/-!
# Dehomogenization, and the equation of a hypersurface on a chart

Under `R[Y₁, …, Yₙ] ≅ R[T₀, …, Tₙ]_{(Tⱼ)}` the fraction `F / Tⱼᵈ`, for `F` homogeneous of
degree `d`, corresponds to `F` with `Tⱼ = 1`.  So a closed subscheme of `ℙⁿ_R` with ideal `(F)` is
defined on `D₊(Tⱼ)` by this polynomial.

## Main definitions

* `DCAG.ProjectiveChart.dehomCoeff`: the ring map `R[T₀, …, Tₙ] → R[Y₁, …, Yₙ]` that sets `Tⱼ = 1`.

## Main results

* `DCAG.ProjectiveChart.chartRingEquiv_dehomCoeff`: it corresponds to `F ↦ F / Tⱼᵈ`.
* `DCAG.ProjectiveChart.ker_app_basicOpen_X_eq_span_dehomCoeff`: the equation of a hypersurface on
  `D₊(Tⱼ)`.

## References

* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
* [Stacks Project, Tag 0801](https://stacks.math.columbia.edu/tag/0801)
-/

@[expose] public noncomputable section

open AlgebraicGeometry MvPolynomial

namespace DCAG.ProjectiveChart

universe u

variable (R : Type u) [CommRing R]

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The inverse of `chartRingEquivDeg0` is `dehom`. -/
theorem chartRingEquivDeg0_symm_apply {n : ℕ} (i : Fin (n + 1)) (u : ChartRing R n i) :
    (chartRingEquivDeg0 R i).symm u = dehom R i u := by
  calc (chartRingEquivDeg0 R i).symm u
      = (dehom R i).comp (chartHom R i).toRingHom ((chartRingEquivDeg0 R i).symm u) :=
        (RingHom.congr_fun (dehom_comp_chartHom R i) _).symm
    _ = dehom R i u := by
        rw [RingHom.comp_apply]
        exact congrArg (dehom R i) ((chartRingEquivDeg0 R i).apply_symm_apply u)

/-- The map `dehom` sends `F / Tᵢᵈ`, for `F` of degree `d`, to `F` with `Tᵢ = 1`. -/
theorem dehom_awayMk {n : ℕ} (i : Fin (n + 1)) (d : ℕ) (F : MvPolynomial (Fin (n + 1)) R)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (d • 1)) :
    dehom R i (HomogeneousLocalization.Away.mk
        (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_degree_one R i) d F hF)
      = dehomPolynomial R i F := by
  simp [dehom, dehomPolynomial, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.Away.val_mk, IsLocalization.Away.lift, IsLocalization.lift_mk',
    IsUnit.liftRight_apply, Localization.mk_eq_mk']

/-- The ring map `R[T₀, …, Tₙ] → R[Y₁, …, Yₙ]` that sets `Tᵢ = 1`. -/
def dehomCoeff {n : ℕ} (i : Fin (n + 1)) :
    MvPolynomial (Fin (n + 1)) R →+* MvPolynomial (Fin n) R :=
  (MvPolynomial.mapEquiv (Fin n) (degreeZeroEquiv R n)).toRingHom.comp (dehomPolynomial R i)

/-- The map `dehomCoeff` is the substitution `Tᵢ ↦ 1`, `T_{i.succAbove a} ↦ Yₐ`. -/
theorem dehomCoeff_eq_aeval {n : ℕ} (i : Fin (n + 1)) (F : MvPolynomial (Fin (n + 1)) R) :
    dehomCoeff R i F
      = MvPolynomial.aeval (fun k ↦ (finSuccEquiv' i k).elim 1 MvPolynomial.X) F := by
  have : dehomCoeff R i
      = (MvPolynomial.aeval
          (fun k ↦ (finSuccEquiv' i k).elim 1 MvPolynomial.X) :
            MvPolynomial (Fin (n + 1)) R →ₐ[R] MvPolynomial (Fin n) R).toRingHom := by
    refine MvPolynomial.ringHom_ext (fun r ↦ ?_) (fun k ↦ ?_)
    · simp [dehomCoeff, dehomPolynomial]
    · cases h : finSuccEquiv' i k <;> simp [dehomCoeff, dehomPolynomial, h]
  exact congrArg (fun g ↦ g F) this

/-- The isomorphism `chartRingEquiv` sends `F` with `Tᵢ = 1`, for `F` of degree `d`, to `F / Tᵢᵈ`.
-/
theorem chartRingEquiv_dehomCoeff {n : ℕ} (i : Fin (n + 1)) (d : ℕ)
    (F : MvPolynomial (Fin (n + 1)) R)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (d • 1)) :
    chartRingEquiv R i (dehomCoeff R i F)
      = HomogeneousLocalization.Away.mk
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_degree_one R i) d F hF := by
  have h := chartRingEquivDeg0_symm_apply R i (HomogeneousLocalization.Away.mk
    (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_degree_one R i) d F hF)
  rw [dehom_awayMk R i d F hF] at h
  have hmm : ∀ x : MvPolynomial (Fin n) (Deg0 R n),
      (MvPolynomial.mapEquiv (Fin n) (degreeZeroEquiv R n).symm)
        ((MvPolynomial.mapEquiv (Fin n) (degreeZeroEquiv R n)) x) = x := by
    intro x
    rw [← MvPolynomial.mapEquiv_symm]
    exact (MvPolynomial.mapEquiv (Fin n) (degreeZeroEquiv R n)).symm_apply_apply x
  rw [show chartRingEquiv R i (dehomCoeff R i F)
      = chartRingEquivDeg0 R i (dehomPolynomial R i F) by
    change chartRingEquivDeg0 R i (MvPolynomial.mapEquiv (Fin n) (degreeZeroEquiv R n).symm
        (MvPolynomial.mapEquiv (Fin n) (degreeZeroEquiv R n) (dehomPolynomial R i F)))
      = chartRingEquivDeg0 R i (dehomPolynomial R i F)
    exact congrArg (chartRingEquivDeg0 R i) (hmm _)]
  rw [← h, RingEquiv.apply_symm_apply]

/-- The isomorphism `sectionsChartEquiv` sends `F` with `Tᵢ = 1`, for `F` of degree `d`, to the
section `F / Tᵢᵈ` over `D₊(Tᵢ)`. -/
theorem sectionsChartEquiv_dehomCoeff {n : ℕ} (i : Fin (n + 1)) (d : ℕ)
    (F : MvPolynomial (Fin (n + 1)) R)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (d • 1)) :
    sectionsChartEquiv R i (dehomCoeff R i F)
      = AlgebraicGeometry.ProjectiveSpectrum.Proj.chartFraction
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (X_mem_degree_one R i) d
          ⟨F, hF⟩ :=
  (RingEquiv.trans_apply ..).trans (congrArg _ (chartRingEquiv_dehomCoeff R i d F hF))

/-- Let `i : Z ⟶ ℙⁿ_R` be a closed immersion whose homogeneous ideal is generated by `F` of degree
`d`.  Then the ideal of `Z` on `D₊(Tⱼ)` is generated by the section `F / Tⱼᵈ`, which corresponds to
`F` with `Tⱼ = 1`. -/
theorem ker_app_basicOpen_X_eq_span_dehomCoeff [IsNoetherianRing R] {n : ℕ} (j : Fin (n + 1))
    {Z : Scheme.{u}}
    (i : Z ⟶ AlgebraicGeometry.Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R))
    [AlgebraicGeometry.IsClosedImmersion i] {d : ℕ} (F : MvPolynomial (Fin (n + 1)) R)
    (hF : F ∈ MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R (d • 1))
    (hideal : AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme
      (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) i = Ideal.span {F}) :
    RingHom.ker (i.app (AlgebraicGeometry.Proj.basicOpen
          (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) R) (MvPolynomial.X j))).hom
      = Ideal.span {sectionsChartEquiv R j (dehomCoeff R j F)} := by
  rw [sectionsChartEquiv_dehomCoeff R j d F hF]
  exact
    AlgebraicGeometry.ProjectiveSpectrum.Proj.ker_app_basicOpen_of_idealOfClosedSubscheme_eq_span _
    (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin (n + 1)) R)
    (X_mem_degree_one R j) i ⟨F, hF⟩ hideal

end DCAG.ProjectiveChart
