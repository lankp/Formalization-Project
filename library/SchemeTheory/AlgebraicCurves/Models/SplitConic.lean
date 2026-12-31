/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceFlat
public import SchemeTheory.AlgebraicCurves.Models.PlaneCurveGorenstein
public import SchemeTheory.AlgebraicCurves.Models.SplitConicModel
public import SchemeTheory.MoreOnMorphisms.Duality.GorensteinMorphisms.Fibres

/-!
# The conic `T₁T₂ = aT₀²` over a Noetherian ring

The plane conic `V(T₁T₂ - aT₀²)` over a Noetherian ring, for any coefficient `a`. For `a` a
uniformizer of a discrete valuation ring it is a model of a curve of genus zero
([Stacks, Tag 0CA0]), in `SchemeTheory/AlgebraicCurves/Models/SplitConicModel.lean`.

## Main results

* `DCAG.Models.GenusZero.conicEquation_dvd_of_dvd_X_zero_mul`: `T₀` is a nonzerodivisor modulo
  `T₁T₂ - aT₀²`, so that the charts of the conic are given by the dehomogenized equations.
* `DCAG.Models.GenusZero.exists_isPullback_conicToSpec`: the conic commutes with base change.
* `DCAG.Models.GenusZero.flat_conicToSpec_of_isNoetherianRing`: the conic is flat.
* `DCAG.Models.GenusZero.isGorenstein_conicToSpec`: the conic is a Gorenstein morphism.

## References

* [Stacks Project, Tag 00MF](https://stacks.math.columbia.edu/tag/00MF)
* [Stacks Project, Tag 0C05](https://stacks.math.columbia.edu/tag/0C05)
* [Stacks Project, Tag 0CA0](https://stacks.math.columbia.edu/tag/0CA0)
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace DCAG.Models.GenusZero

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] (a : R)

/-- The coordinate `T₀` is a nonzerodivisor modulo `T₁T₂ - aT₀²`, over every ring. -/
theorem conicEquation_dvd_of_dvd_X_zero_mul (x : MvPolynomial (Fin 3) R)
    (hx : conicEquation a ∣ X 0 * x) : conicEquation a ∣ x := by
  obtain ⟨g, hg⟩ := hx
  let e := finSuccEquiv R 2
  have he : e (conicEquation a) =
      Polynomial.C (X 0 * X 1) - Polynomial.C (C a) * Polynomial.X ^ 2 := by
    have h1 : e (X 1) = Polynomial.C (X 0) := finSuccEquiv_X_succ (j := 0)
    have h2 : e (X 2) = Polynomial.C (X 1) := finSuccEquiv_X_succ (j := 1)
    have h0 : e (X 0) = Polynomial.X := finSuccEquiv_X_zero
    have hC : e (C a) = Polynomial.C (C a) := by simpa using (finSuccEquiv R 2).commutes a
    rw [conicEquation, map_sub, map_mul, map_mul, map_pow, h0, h1, h2, hC, Polynomial.C_mul]
  have hg' : Polynomial.X * e x = e (conicEquation a) * e g := by
    rw [← map_mul, ← hg, map_mul, show e (X 0) = Polynomial.X from finSuccEquiv_X_zero]
  have h0 : (X 0 * X 1 : MvPolynomial (Fin 2) R) * (e g).coeff 0 = 0 := by
    have := congrArg (Polynomial.coeff · 0) hg'
    simpa [he, Polynomial.mul_coeff_zero] using this.symm
  have h1 : (e g).coeff 0 = 0 := by
    rw [mul_assoc] at h0
    have h3 : X 1 * (e g).coeff 0 = 0 :=
      (isRegular_X (R := R) (n := (0 : Fin 2))).left (h0.trans (mul_zero _).symm)
    exact (isRegular_X (R := R) (n := (1 : Fin 2))).left (h3.trans (mul_zero _).symm)
  obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.2 h1
  refine ⟨e.symm q, e.injective ?_⟩
  rw [map_mul, e.apply_symm_apply]
  have : Polynomial.X * e x = Polynomial.X * (e (conicEquation a) * q) := by
    rw [hg', hq]; ring
  exact Polynomial.isRegular_X.left this

/-- No dehomogenization of `T₁T₂ - aT₀²` is zero. -/
theorem dehomCoeff_conicEquation_ne_zero {k : Type u} [CommRing k] [Nontrivial k] (a : k)
    (l : Fin 3) : DCAG.ProjectiveChart.dehomCoeff k l (conicEquation a) ≠ 0 := by
  intro h
  obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by fin_cases l <;> simp
  · rw [dehomCoeff_conicEquation_zero, nodalEquation_def] at h
    have h1 := congrArg (MvPolynomial.eval ![1, a + 1]) h
    simp at h1
  · rw [dehomCoeff_conicEquation_one] at h
    simpa using congrArg (MvPolynomial.eval ![0, 1]) h
  · rw [dehomCoeff_conicEquation_two] at h
    simpa using congrArg (MvPolynomial.eval ![0, 1]) h

/-- **The conic commutes with base change.**  For a ring map `φ : R →+* S`, the conic of `φ a` over
`S` is the base change of the conic of `a` along `Spec S ⟶ Spec R`. -/
theorem exists_isPullback_conicToSpec {S : Type u} [CommRing S] (φ : R →+* S) :
    ∃ g : conicScheme (φ a) ⟶ conicScheme a,
      IsPullback g (conicToSpec (φ a)) (conicToSpec a) (Spec.map (CommRingCat.ofHom φ)) := by
  have h := PlaneCurveModel.isPullback_mapMap (conicEquation a) (isHomogeneous_conicEquation a) φ
  have key : ∀ (G : MvPolynomial (Fin 3) S) (hG : G.IsHomogeneous 2)
      (_ : MvPolynomial.map φ (conicEquation a) = G),
      ∃ g : PlaneCurveModel.scheme G hG ⟶ conicScheme a,
        IsPullback g (PlaneCurveModel.toSpec G hG) (conicToSpec a)
          (Spec.map (CommRingCat.ofHom φ)) := by
    rintro _ hG rfl
    exact ⟨_, h⟩
  exact key _ _ (map_conicEquation a φ)

/-- The conic over a field is Gorenstein, for every coefficient. -/
theorem isGorenstein_conicScheme {k : Type u} [Field k] (a : k) :
    AlgebraicGeometry.IsGorenstein (conicScheme a) :=
  PlaneCurveModel.isGorenstein_scheme _ _ 0 (conicEquation_dvd_of_dvd_X_zero_mul a)
    (dehomCoeff_conicEquation_ne_zero a)

/-- The fibres of the conic are Gorenstein. -/
theorem isGorenstein_fiber_conicToSpec (y : Spec (CommRingCat.of R)) :
    AlgebraicGeometry.IsGorenstein ((conicToSpec a).fiber y) := by
  obtain ⟨φ, hφ⟩ : ∃ φ : R →+* (Spec (CommRingCat.of R)).residueField y,
      Spec.map (CommRingCat.ofHom φ) = (Spec (CommRingCat.of R)).fromSpecResidueField y := by
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective ((Spec (CommRingCat.of R)).fromSpecResidueField y)
    exact ⟨ψ.hom, hψ⟩
  obtain ⟨g, hg⟩ := exists_isPullback_conicToSpec a φ
  have := isGorenstein_conicScheme (φ a)
  rw [hφ] at hg
  let e : (conicToSpec a).fiber y ≅ conicScheme (φ a) :=
    (IsPullback.of_hasPullback (conicToSpec a) _).isoIsPullback _ _ hg
  exact AlgebraicGeometry.isGorenstein_of_isOpenImmersion e.hom

variable [IsNoetherianRing R]

/-- The chart rings of the conic are flat over `R`: a coefficient of each chart equation is `1`. -/
theorem flat_conicChart (k : Fin 3) :
    Module.Flat R (MvPolynomial (Fin 2) R ⧸
      Ideal.span {DCAG.ProjectiveChart.dehomCoeff R k (conicEquation a)}) := by
  refine flat_quotient_span_singleton fun p hp h ↦ hp.ne_top ((Ideal.eq_top_iff_one _).2 ?_)
  obtain rfl | rfl | rfl : k = 0 ∨ k = 1 ∨ k = 2 := by fin_cases k <;> simp
  · rw [dehomCoeff_conicEquation_zero, nodalEquation_def] at h
    have := mem_map_C_iff.1 h (Finsupp.single 0 1 + Finsupp.single 1 1)
    have h2 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 1 + Finsupp.single 1 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    have h3 : (MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) R).coeff
        (Finsupp.single 0 1 + Finsupp.single 1 1) = 1 := by
      rw [coeff_X_mul, coeff_X_same]
    simpa [coeff_C, h2, h3] using this
  · rw [dehomCoeff_conicEquation_one] at h
    have := mem_map_C_iff.1 h (Finsupp.single 1 1)
    have h2 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    simpa [coeff_X_pow, coeff_C_mul, h2] using this
  · rw [dehomCoeff_conicEquation_two] at h
    have := mem_map_C_iff.1 h (Finsupp.single 1 1)
    have h2 : (Finsupp.single 0 2 : Fin 2 →₀ ℕ) ≠ Finsupp.single 1 1 := fun h ↦ by
      simpa using DFunLike.congr_fun h 0
    simpa [coeff_X_pow, coeff_C_mul, h2] using this

/-- **The conic is flat** over every Noetherian ring, for every coefficient: its chart equations
vanish on no fibre [Stacks, Tag 00MF]. -/
theorem flat_conicToSpec_of_isNoetherianRing : Flat (conicToSpec a) :=
  PlaneCurveModel.hasRingHomProperty_toSpec_of_dvd (P := @Flat) _ _ 0
    (conicEquation_dvd_of_dvd_X_zero_mul a)
    fun k ↦ RingHom.flat_algebraMap_iff.2 (flat_conicChart a k)

/-- **The conic is a Gorenstein morphism** over every Noetherian ring, for every coefficient: it is
flat with Gorenstein fibres [Stacks, Tag 0C05]. -/
theorem isGorenstein_conicToSpec :
    (conicToSpec a).IsGorenstein
      fun y ↦ (isGorenstein_fiber_conicToSpec a y).toIsLocallyNoetherian := by
  have := flat_conicToSpec_of_isNoetherianRing a
  exact Scheme.Hom.isGorensteinAt_of_flat_of_isGorenstein_fiber _ _
    (isGorenstein_fiber_conicToSpec a)

end DCAG.Models.GenusZero
