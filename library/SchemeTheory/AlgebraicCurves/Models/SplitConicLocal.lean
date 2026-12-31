/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.MvPolynomial.PlaneConic
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Hypersurface
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.MvPolynomial
public import SchemeTheory.AlgebraicCurves.Models.SplitConic
public import SchemeTheory.MorphismsOfSchemes.VeryAmpleAffineBase.ChartBasicOpen
public import SchemeTheory.Schemes.OpenImmersionStalk

/-!
# The local rings of the conic `T₁T₂ = aT₀²`

The conic `T₁T₂ = aT₀²` over a ring is described on its three standard charts.  Over a field with `a
≠ 0` it is regular; over a Noetherian domain it is singular at the point `T₁ = T₂ = 0` of the fibres
over which `a` vanishes to order at least two.

## Main definitions

* `DCAG.Models.GenusZero.chartZeroEquiv`, `DCAG.Models.GenusZero.chartOneEquiv`,
  `DCAG.Models.GenusZero.chartTwoEquiv`: the rings of functions on the charts of the conic over a
  field.

## Main results

* `DCAG.Models.GenusZero.nonempty_chart_iso_spec`,
  `DCAG.Models.GenusZero.isRegular_conicScheme_of_ne_zero`: over a field, the charts of the conic
  with coefficient `a ≠ 0` are the spectra of `k[x]`, `k[x]` and `k[x, x⁻¹]`, and the conic is
  regular.
* `DCAG.Models.GenusZero.exists_isOpenImmersion_chartZero`: the chart `T₀ ≠ 0` of the conic is the
  spectrum of `R[x, y]/(xy - a)`, with `x = T₁/T₀` and `y = T₂/T₀`.
* `DCAG.Models.GenusZero.exists_stalk_ringEquiv_and_not_isRegularLocalRing`: let `(π)` be a
  maximal ideal of a Noetherian domain `R` at which `R` is regular.  Then the conic
  `T₁T₂ = πᵐT₀²` is singular at the point `T₁ = T₂ = 0` of the fibre over `(π)`, for `m ≥ 2`.

## References

* [Lan26g] Example 8.5.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace DCAG.Models.GenusZero

attribute [local instance] MvPolynomial.gradedAlgebra

/-! ### The charts of the conic over a field -/

section Field

variable {k : Type u} [Field k]

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the chart `z ≠ 0`. The chart `T₀ ≠ 0` of the
conic with nonzero coefficient is the spectrum of `k[x, x⁻¹]`.

The source statement is quoted at `DCAG.Models.GenusZero.chartOneEquiv`; it is the case
`k = 𝔽₂`, `a = 1`. -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(chart z)"]
def chartZeroEquiv (a : kˣ) :
    Γ(conicScheme (a : k), PlaneCurveModel.chart _ (isHomogeneous_conicEquation (a : k)) 0) ≃+*
      LaurentPolynomial k :=
  (PlaneCurveModel.chartEquivOfDvd _ _ 0 (conicEquation_dvd_of_dvd_X_zero_mul (a : k)) 0).symm.trans
    ((Ideal.quotEquivOfEq (by rw [dehomCoeff_conicEquation_zero, nodalEquation_def])).trans
      (quotientHyperbolaEquiv a))

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the chart `x ≠ 0`. The chart `T₁ ≠ 0` of the
conic is the spectrum of `k[x]`.

Source statement: "On the affine opens $x\neq 0$, $y\neq 0$, and $z\neq 0$ it is respectively
isomorphic to $\operatorname{Spec}(\mathbb{F}_2[z])$, $\operatorname{Spec}(\mathbb{F}_2[z])$, and
$\operatorname{Spec}(\mathbb{F}_2[x,x^{-1}])$."  It is the case `k = 𝔽₂`, `a = 1`, with `x = T₁`,
`y = T₂` and `z = T₀`. -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(chart x)"]
def chartOneEquiv (a : k) :
    Γ(conicScheme a, PlaneCurveModel.chart _ (isHomogeneous_conicEquation a) 1) ≃+*
      Polynomial k :=
  (PlaneCurveModel.chartEquivOfDvd _ _ 0 (conicEquation_dvd_of_dvd_X_zero_mul a) 1).symm.trans
    ((Ideal.quotEquivOfEq (by rw [dehomCoeff_conicEquation_one])).trans (quotientParabolaEquiv a))

/-- **Example 8.5** (`ex:arithmetic_conic_bundle`), the chart `y ≠ 0`. The chart `T₂ ≠ 0` of the
conic is the spectrum of `k[x]`.

The source statement is quoted at `DCAG.Models.GenusZero.chartOneEquiv`; it is the case
`k = 𝔽₂`, `a = 1`. -/
@[paper Lan26g "ex:arithmetic_conic_bundle" "(chart y)"]
def chartTwoEquiv (a : k) :
    Γ(conicScheme a, PlaneCurveModel.chart _ (isHomogeneous_conicEquation a) 2) ≃+*
      Polynomial k :=
  (PlaneCurveModel.chartEquivOfDvd _ _ 0 (conicEquation_dvd_of_dvd_X_zero_mul a) 2).symm.trans
    ((Ideal.quotEquivOfEq (by rw [dehomCoeff_conicEquation_two])).trans (quotientParabolaEquiv a))

/-- The opens `T₁ ≠ 0`, `T₂ ≠ 0` and `T₀ ≠ 0` of the conic `T₁T₂ = aT₀²` over a field, for `a ≠ 0`,
are the spectra of `k[x]`, `k[x]` and `k[x, x⁻¹]`. -/
theorem nonempty_chart_iso_spec (a : kˣ) :
    Nonempty ((PlaneCurveModel.chart _ (isHomogeneous_conicEquation (a : k)) 1).toScheme ≅
        Spec (.of (Polynomial k))) ∧
      Nonempty ((PlaneCurveModel.chart _ (isHomogeneous_conicEquation (a : k)) 2).toScheme ≅
        Spec (.of (Polynomial k))) ∧
      Nonempty ((PlaneCurveModel.chart _ (isHomogeneous_conicEquation (a : k)) 0).toScheme ≅
        Spec (.of (LaurentPolynomial k))) := by
  have h (i : Fin 3) {A : Type u} [CommRing A]
      (e : Γ(conicScheme (a : k), PlaneCurveModel.chart _ (isHomogeneous_conicEquation (a : k)) i)
        ≃+* A) :
      Nonempty ((PlaneCurveModel.chart _ (isHomogeneous_conicEquation (a : k)) i).toScheme ≅
        Spec (.of A)) :=
    ⟨(PlaneCurveModel.isAffineOpen_chart _ (isHomogeneous_conicEquation (a : k)) i).isoSpec ≪≫
      Scheme.Spec.mapIso e.toCommRingCatIso.symm.op⟩
  exact ⟨h 1 (chartOneEquiv _), h 2 (chartTwoEquiv _), h 0 (chartZeroEquiv a)⟩

/-- **The conic `T₁T₂ = aT₀²` over a field is regular** for `a ≠ 0`, in every characteristic. -/
theorem isRegular_conicScheme_of_ne_zero {a : k} (ha : a ≠ 0) : IsRegular (conicScheme a) := by
  intro x
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((PlaneCurveModel.iSup_chart_eq_top _ (isHomogeneous_conicEquation a)).symm ▸
      TopologicalSpace.Opens.mem_top x)
  refine ⟨⟨_, PlaneCurveModel.isAffineOpen_chart _ (isHomogeneous_conicEquation a) l⟩, hl, ?_⟩
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  · have : IsRegularRing (LaurentPolynomial k) :=
      isRegularRing_of_isLocalization (R := Polynomial k) (Submonoid.powers Polynomial.X)
    exact .of_ringEquiv (chartZeroEquiv (Units.mk0 a ha)).symm
  · exact .of_ringEquiv (chartOneEquiv a).symm
  · exact .of_ringEquiv (chartTwoEquiv a).symm

end Field

/-! ### The local rings in the chart `T₀ ≠ 0` -/

variable {R : Type u} [CommRing R]

/-- The dehomogenization at `T₀` takes `Tᵢ₊₁` to the `i`-th variable of the chart. -/
theorem dehomCoeff_zero_X_succ (i : Fin 2) :
    DCAG.ProjectiveChart.dehomCoeff R 0 (X i.succ) = X i := by
  have h : finSuccEquiv' (0 : Fin 3) i.succ = some i := by fin_cases i <;> decide
  rw [DCAG.ProjectiveChart.dehomCoeff_eq_aeval, aeval_X, h, Option.elim_some]

/-- The locus in the chart `T₀ ≠ 0` of `ℙ²_R` at which the coordinate function `Tᵢ₊₁/T₀` does not
vanish is the intersection with the chart `Tᵢ₊₁ ≠ 0`. -/
theorem basicOpen_sectionsChartEquiv_X (i : Fin 2) :
    (AlgebraicGeometry.Proj (homogeneousSubmodule (Fin 3) R)).basicOpen
        (DCAG.ProjectiveChart.sectionsChartEquiv R (0 : Fin 3) (X i)) =
      Proj.basicOpen (homogeneousSubmodule (Fin 3) R) (X 0) ⊓
        Proj.basicOpen (homogeneousSubmodule (Fin 3) R) (X i.succ) := by
  have h1 : (X i.succ : MvPolynomial (Fin 3) R) ∈ homogeneousSubmodule (Fin 3) R (1 • 1) :=
    DCAG.ProjectiveChart.X_mem_degree_one R i.succ
  rw [← dehomCoeff_zero_X_succ,
    DCAG.ProjectiveChart.sectionsChartEquiv_dehomCoeff R 0 1 (X i.succ) h1]
  exact DCAG.ProjChartBasicOpen.basicOpen_awayToSection_mk _
    (DCAG.ProjectiveChart.X_mem_degree_one R 0) Nat.one_pos 1 _ h1

variable [IsNoetherianRing R]

/-- **The chart `T₀ ≠ 0` of the conic `T₁T₂ = aT₀²`** is the spectrum of `R[x, y]/(xy - a)` over
`Spec R`, with `x = T₁/T₀` and `y = T₂/T₀`: the loci `T₁ ≠ 0` and `T₂ ≠ 0` in it are those at which
`x` and `y` do not vanish. -/
theorem exists_isOpenImmersion_chartZero (a : R) :
    ∃ (j : Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation R a})) ⟶ conicScheme a)
      (_ : IsOpenImmersion j),
      j.opensRange = PlaneCurveModel.chart _ (isHomogeneous_conicEquation a) 0 ∧
      j ≫ conicToSpec a = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp C)) ∧
      ∀ i : Fin 2, j ⁻¹ᵁ PlaneCurveModel.chart _ (isHomogeneous_conicEquation a) i.succ =
        PrimeSpectrum.basicOpen (Ideal.Quotient.mk _ (X i)) := by
  have hU := PlaneCurveModel.isAffineOpen_chart _ (isHomogeneous_conicEquation a) 0
  rw [← dehomCoeff_conicEquation_zero]
  let e := PlaneCurveModel.chartEquivOfDvd _ (isHomogeneous_conicEquation a) 0
    (conicEquation_dvd_of_dvd_X_zero_mul a) 0
  refine ⟨Spec.map e.toCommRingCatIso.inv ≫ hU.fromSpec, inferInstance, ?_, ?_, fun i ↦ ?_⟩
  · rw [Scheme.Hom.opensRange_comp_of_isIso, hU.opensRange_fromSpec]
  · rw [Category.assoc, ← IsAffineOpen.SpecMap_appLE_fromSpec _ (isAffineOpen_top _) hU le_top,
      IsAffineOpen.fromSpec_top, Scheme.isoSpec_Spec_inv, ← Spec.map_comp, ← Spec.map_comp]
    congr 1
    ext r
    exact (e.symm_apply_eq).2 (PlaneCurveModel.chartEquivOfDvd_mk_C _ _ 0
      (conicEquation_dvd_of_dvd_X_zero_mul a) 0 r).symm
  · have h : (conicScheme a).basicOpen (e (Ideal.Quotient.mk _ (X i))) =
        PlaneCurveModel.chart _ (isHomogeneous_conicEquation a) 0 ⊓
          PlaneCurveModel.chart _ (isHomogeneous_conicEquation a) i.succ := by
      exact (Scheme.preimage_basicOpen (PlaneCurveModel.embedding _ _) _).symm.trans
        (congrArg (PlaneCurveModel.embedding _ _ ⁻¹ᵁ ·) (basicOpen_sectionsChartEquiv_X i))
    have h' : hU.fromSpec ⁻¹ᵁ PlaneCurveModel.chart _ (isHomogeneous_conicEquation a) i.succ =
        PrimeSpectrum.basicOpen (e (Ideal.Quotient.mk _ (X i))) := by
      rw [← hU.fromSpec_preimage_basicOpen, h, Scheme.Hom.preimage_inf, hU.fromSpec_preimage_self,
        top_inf_eq]
    rw [Scheme.Hom.comp_preimage, h']
    ext q
    change e.symm (e _) ∉ q.asIdeal ↔ _
    exact iff_of_eq (congrArg (· ∉ q.asIdeal) (e.symm_apply_apply _))

/-- The ideal `(π, x, y)` of `R[x, y]` is prime if `(π)` is a maximal ideal of `R`. -/
instance instIsPrimeNodalOriginIdeal {π : R} [h : (Ideal.span {π}).IsMaximal] :
    (nodalOriginIdeal R π).IsPrime :=
  (isMaximal_nodalOriginIdeal h).isPrime

omit [IsNoetherianRing R] in
/-- The ideal `(π, x, y)` of `R[x, y]` lies over the maximal ideal `(π)` of `R`. -/
private theorem comap_C_nodalOriginIdeal (π : R) [h : (Ideal.span {π}).IsMaximal] :
    (nodalOriginIdeal R π).comap C = Ideal.span {π} := by
  refine (h.eq_of_le (Ideal.IsPrime.comap _).ne_top ?_).symm
  exact (Ideal.span_singleton_le_iff_mem _).2 (C_mem_nodalOriginIdeal π)

omit [IsNoetherianRing R] in
/-- The equation of the nodal curve is not zero. -/
private theorem nodalEquation_ne_zero [Nontrivial R] (a : R) : nodalEquation R a ≠ 0 := fun h ↦ by
  simpa [nodalEquation_def] using congrArg (MvPolynomial.eval ![1, a + 1]) h

/-- **The singular point of the conic `T₁T₂ = πᵐT₀²`, `m ≥ 2`.**  Let `R` be a Noetherian domain and
`(π)` a maximal ideal at which `R` is regular.  The chart `T₀ ≠ 0` of the conic is the spectrum of
`R[x, y]/(xy - πᵐ)`, and the point `v` of this chart with ideal `(π, x, y)` lies over `(π)` and is
the point `T₁ = T₂ = 0` of the fibre.  Its local ring is `R[x, y]_{(π, x, y)}/(xy - πᵐ)`.  The ring
`R[x, y]_{(π, x, y)}` is regular and `xy - πᵐ` lies in the square of its maximal ideal; the local
ring of `v` is not regular. -/
theorem exists_stalk_ringEquiv_and_not_isRegularLocalRing [IsDomain R] {π : R}
    [(Ideal.span {π}).IsMaximal] [hreg : IsRegularLocalRing (Localization.AtPrime (Ideal.span {π}))]
    {m : ℕ} (hm : 2 ≤ m) :
    ∃ (j : Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation R (π ^ m)})) ⟶
        conicScheme (π ^ m)) (_ : IsOpenImmersion j)
      (q : Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation R (π ^ m)}))),
      j.opensRange = PlaneCurveModel.chart _ (isHomogeneous_conicEquation (π ^ m)) 0 ∧
      j ≫ conicToSpec (π ^ m) = Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp C)) ∧
      q.asIdeal = (nodalOriginIdeal R π).map (Ideal.Quotient.mk _) ∧
      j q ∉ PlaneCurveModel.chart _ (isHomogeneous_conicEquation (π ^ m)) 1 ∧
      j q ∉ PlaneCurveModel.chart _ (isHomogeneous_conicEquation (π ^ m)) 2 ∧
      (conicToSpec (π ^ m) (j q)).asIdeal = Ideal.span {π} ∧
      Nonempty ((conicScheme (π ^ m)).presheaf.stalk (j q) ≃+*
        Localization.AtPrime (nodalOriginIdeal R π) ⧸ Ideal.span
          {(algebraMap _ _ (nodalEquation R (π ^ m)) :
            Localization.AtPrime (nodalOriginIdeal R π))}) ∧
      IsRegularLocalRing (Localization.AtPrime (nodalOriginIdeal R π)) ∧
      algebraMap _ (Localization.AtPrime (nodalOriginIdeal R π)) (nodalEquation R (π ^ m)) ∈
        IsLocalRing.maximalIdeal (Localization.AtPrime (nodalOriginIdeal R π)) ^ 2 ∧
      ¬ IsRegularLocalRing ((conicScheme (π ^ m)).presheaf.stalk (j q)) := by
  have h2 := nodalEquation_mem_sq_nodalOriginIdeal π hm
  have hcomap := comap_C_nodalOriginIdeal π
  obtain ⟨j, hj, hrange, hover, hchart⟩ := exists_isOpenImmersion_chartZero (π ^ m)
  obtain ⟨q, hq, hqQ, ⟨E₁⟩⟩ := Ideal.exists_localization_quotient_ringEquiv (nodalOriginIdeal R π)
    (Ideal.pow_le_self two_ne_zero h2)
  let v : Spec (.of (MvPolynomial (Fin 2) R ⧸ Ideal.span {nodalEquation R (π ^ m)})) := ⟨q, hq⟩
  obtain ⟨E₂⟩ := IsOpenImmersion.nonempty_stalk_ringEquiv j v
  have hv (i : Fin 2) :
      j v ∉ PlaneCurveModel.chart _ (isHomogeneous_conicEquation (π ^ m)) i.succ := by
    rw [← Scheme.Hom.mem_preimage, hchart]
    exact not_not.2 ((hqQ _).2 (X_mem_nodalOriginIdeal π i))
  have hmap : q = (nodalOriginIdeal R π).map (Ideal.Quotient.mk _) := by
    refine le_antisymm (fun r hr ↦ ?_) (Ideal.map_le_iff_le_comap.2 fun r hr ↦ (hqQ r).2 hr)
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective r
    exact Ideal.mem_map_of_mem _ ((hqQ r).1 hr)
  have hbase : (conicToSpec (π ^ m) (j v)).asIdeal = Ideal.span {π} := by
    rw [← hcomap, ← Scheme.Hom.comp_apply, hover]
    exact Ideal.ext fun r ↦ hqQ (C r)
  have : IsRegularLocalRing (Localization.AtPrime ((nodalOriginIdeal R π).comap C)) := by
    convert hreg
  have := MvPolynomial.isRegularLocalRing_localization_atPrime (nodalOriginIdeal R π)
  have h2' : algebraMap _ (Localization.AtPrime (nodalOriginIdeal R π)) (nodalEquation R (π ^ m)) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime (nodalOriginIdeal R π)) ^ 2 := by
    rw [← IsLocalization.AtPrime.map_eq_maximalIdeal (nodalOriginIdeal R π), ← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ h2
  refine ⟨j, hj, v, hrange, hover, hmap, hv 0, hv 1, hbase, ⟨E₂.trans E₁⟩, this, h2', fun h ↦
    (IsRegularLocalRing.quotient_span_singleton_iff (Ideal.pow_le_self two_ne_zero h2')
      fun h ↦ nodalEquation_ne_zero (π ^ m) ?_).1 (.of_ringEquiv (E₂.trans E₁)) h2'⟩
  exact IsLocalization.injective (Localization.AtPrime (nodalOriginIdeal R π))
    (Ideal.primeCompl_le_nonZeroDivisors (nodalOriginIdeal R π)) (h.trans (map_zero _).symm)

end DCAG.Models.GenusZero
