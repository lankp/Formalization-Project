/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/WeierstrassFamilySmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; a part of the file; names, texts,
proofs, imports.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Charts
public import SchemeTheory.AlgebraicCurves.PlaneCurveSmooth

/-!
# A Weierstrass cubic with invertible discriminant is smooth

## Main results

* `WeierstrassCurve.span_affine_pderiv_eq_top`, `WeierstrassCurve.span_chartY_pderiv_eq_top`: if the
  discriminant is a unit, the partial derivatives of the equations of the charts $z = 1$ and $y = 1$
  generate the unit ideal at every solution.
* `WeierstrassCurve.smoothOfRelativeDimension_planeCubicToSpec`: then the plane cubic is smooth of
  relative dimension one over the base.

## References

* [Stacks Project, Tag 072S](https://stacks.math.columbia.edu/tag/072S)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial

universe u

namespace WeierstrassCurve

/-! ### The Jacobian criterion on the two charts -/

section Jacobian

variable {T : Type*} [CommRing T] (W : WeierstrassCurve T)

/-- **At a solution of an affine Weierstrass equation with invertible discriminant the partial
derivatives generate the unit ideal.** Over a field this is Mathlib's
`WeierstrassCurve.Affine.equation_iff_nonsingular_of_Δ_ne_zero`. -/
theorem span_affine_pderiv_eq_top (hΔ : IsUnit W.Δ) (u v : T)
    (h : v ^ 2 + W.a₁ * u * v + W.a₃ * v - (u ^ 3 + W.a₂ * u ^ 2 + W.a₄ * u + W.a₆) = 0) :
    Ideal.span {W.a₁ * v - (3 * u ^ 2 + 2 * W.a₂ * u + W.a₄), 2 * v + W.a₁ * u + W.a₃} = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field M
  let φ := Ideal.Quotient.mk M
  have hX : φ (W.a₁ * v - (3 * u ^ 2 + 2 * W.a₂ * u + W.a₄)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hY : φ (2 * v + W.a₁ * u + W.a₃) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hΔ' : (W.map φ).Δ ≠ 0 := by rw [map_Δ]; exact (hΔ.map φ).ne_zero
  have hns := ((W.map φ).toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ').mp
    (((W.map φ).toAffine.equation_iff' (φ u) (φ v)).mpr (by simpa using congrArg φ h))
  rw [Affine.nonsingular_iff'] at hns
  exact hns.2.elim (fun h ↦ h (by simpa [map_ofNat] using hX))
    fun h ↦ h (by simpa [map_ofNat] using hY)

/-- Over a field, at a solution of the Weierstrass equation of the chart `y = 1` with nonzero
discriminant one of the two partial derivatives is nonzero. -/
private theorem chartY_pderiv_ne_zero {k : Type*} [Field k] (W : WeierstrassCurve k)
    (hΔ : W.Δ ≠ 0) (u v : k)
    (h : v + W.a₁ * u * v + W.a₃ * v ^ 2 -
      (u ^ 3 + W.a₂ * u ^ 2 * v + W.a₄ * u * v ^ 2 + W.a₆ * v ^ 3) = 0)
    (hX : W.a₁ * v - (3 * u ^ 2 + 2 * W.a₂ * u * v + W.a₄ * v ^ 2) = 0) :
    1 + W.a₁ * u + 2 * W.a₃ * v - (W.a₂ * u ^ 2 + 2 * W.a₄ * u * v + 3 * W.a₆ * v ^ 2) ≠ 0 := by
  intro hZ
  rcases eq_or_ne v 0 with rfl | hv
  · obtain rfl : u = 0 := by simpa using h
    simp at hZ
  · have hns := (W.toAffine.equation_iff_nonsingular_of_Δ_ne_zero hΔ).mp
      ((W.toAffine.equation_iff' (u / v) (1 / v)).mpr (by field_simp; linear_combination h))
    rw [Affine.nonsingular_iff'] at hns
    refine hns.2.elim (fun h ↦ h ?_) fun h' ↦ h' ?_
    · field_simp
      linear_combination hX
    · field_simp
      refine mul_left_cancel₀ hv ?_
      linear_combination 3 * h - u * hX - v * hZ

/-- **At a solution of the Weierstrass equation of the chart `y = 1` with invertible discriminant
the partial derivatives generate the unit ideal.** -/
theorem span_chartY_pderiv_eq_top (hΔ : IsUnit W.Δ) (u v : T)
    (h : v + W.a₁ * u * v + W.a₃ * v ^ 2 -
      (u ^ 3 + W.a₂ * u ^ 2 * v + W.a₄ * u * v ^ 2 + W.a₆ * v ^ 3) = 0) :
    Ideal.span {W.a₁ * v - (3 * u ^ 2 + 2 * W.a₂ * u * v + W.a₄ * v ^ 2),
      1 + W.a₁ * u + 2 * W.a₃ * v - (W.a₂ * u ^ 2 + 2 * W.a₄ * u * v + 3 * W.a₆ * v ^ 2)} = ⊤ := by
  by_contra hne
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  let := Ideal.Quotient.field M
  let φ := Ideal.Quotient.mk M
  have hX : φ (W.a₁ * v - (3 * u ^ 2 + 2 * W.a₂ * u * v + W.a₄ * v ^ 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hZ : φ (1 + W.a₁ * u + 2 * W.a₃ * v -
      (W.a₂ * u ^ 2 + 2 * W.a₄ * u * v + 3 * W.a₆ * v ^ 2)) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (by simp)))
  have hΔ' : (W.map φ).Δ ≠ 0 := by rw [map_Δ]; exact (hΔ.map φ).ne_zero
  exact chartY_pderiv_ne_zero (W.map φ) hΔ' (φ u) (φ v) (by simpa using congrArg φ h)
    (by simpa [map_ofNat] using hX) (by simpa [map_ofNat] using hZ)

end Jacobian

/-! ### Smoothness -/

namespace PlaneCubic

variable {R : Type u} [CommRing R] (W : WeierstrassCurve R)

/-- **The coordinate ring of the chart `D₊(z)` is locally standard smooth of relative dimension one
over `R`** if the discriminant is a unit. -/
theorem locally_isStandardSmoothOfRelativeDimension_coordinateRing (hΔ : IsUnit W.Δ) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R W.toAffine.CoordinateRing) := by
  refine AdjoinRoot.locally_isStandardSmoothOfRelativeDimension_of_equivMvPolynomial _ ?_
  set f := Polynomial.Bivariate.equivMvPolynomial R W.toAffine.polynomial
  have hf : f = X 1 ^ 2 + C W.a₁ * X 0 * X 1 + C W.a₃ * X 1 -
      (X 0 ^ 3 + C W.a₂ * X 0 ^ 2 + C W.a₄ * X 0 + C W.a₆) := by
    simp [f, Affine.polynomial]
    ring
  refine locally_isStandardSmoothOfRelativeDimension_of_span_pderiv_eq_top f ?_
  let ψ := Ideal.Quotient.mk (Ideal.span {f})
  convert span_affine_pderiv_eq_top (W.map (ψ.comp C)) (by rw [map_Δ]; exact hΔ.map _)
    (ψ (X 0)) (ψ (X 1)) ?_ using 3
  · simp [hf, pderiv_X, ψ, map_ofNat]
    ring
  · simp [hf, pderiv_X, ψ, map_ofNat]
  · simpa [hf, ψ] using Ideal.Quotient.mk_singleton_self f

/-- **The coordinate ring of the chart `D₊(y)` is locally standard smooth of relative dimension one
over `R`** if the discriminant is a unit. -/
theorem locally_isStandardSmoothOfRelativeDimension_chartYRing (hΔ : IsUnit W.Δ) :
    RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1)
      (algebraMap R (ChartYRing W)) := by
  refine AdjoinRoot.locally_isStandardSmoothOfRelativeDimension_of_equivMvPolynomial _ ?_
  set g := Polynomial.Bivariate.equivMvPolynomial R (chartYPolynomial W)
  have hg : g = X 1 ^ 3 + C W.a₂ * X 0 * X 1 ^ 2 + (C W.a₄ * X 0 ^ 2 - C W.a₁ * X 0) * X 1 -
      (X 0 + C W.a₃ * X 0 ^ 2 - C W.a₆ * X 0 ^ 3) := by
    simp [g, chartYPolynomial]
  refine locally_isStandardSmoothOfRelativeDimension_of_span_pderiv_eq_top g ?_
  let ψ := Ideal.Quotient.mk (Ideal.span {g})
  rw [Ideal.span_pair_comm, ← Ideal.span_pair_neg, ← Ideal.span_insert_neg]
  convert span_chartY_pderiv_eq_top (W.map (ψ.comp C)) (by rw [map_Δ]; exact hΔ.map _)
    (ψ (X 1)) (ψ (X 0)) ?_ using 3
  · simp [hg, pderiv_X, ψ, map_ofNat]
    ring
  · simp [hg, pderiv_X, ψ, map_ofNat]
    ring
  · have h := (congrArg ψ hg).symm.trans (Ideal.Quotient.mk_singleton_self g)
    simp only [map_add, map_sub, map_mul, map_pow] at h
    simp only [map_a₁, map_a₂, map_a₃, map_a₄, map_a₆, RingHom.comp_apply]
    linear_combination -h

end PlaneCubic

/-- A property of morphisms that is local on the source holds for `f` if it holds on two open
immersions that cover the source. -/
private theorem of_opensRange_sup_eq_top {P : MorphismProperty Scheme.{u}}
    [IsZariskiLocalAtSource P] {X Y U V : Scheme.{u}} {f : X ⟶ Y} (i : U ⟶ X) (j : V ⟶ X)
    [IsOpenImmersion i] [IsOpenImmersion j] (h : i.opensRange ⊔ j.opensRange = ⊤)
    (hi : P (i ≫ f)) (hj : P (j ≫ f)) : P f := by
  have key : ∀ {W : Scheme.{u}} (g : W ⟶ X) [IsOpenImmersion g], P (g ≫ f) →
      P (g.opensRange.ι ≫ f) := fun g _ hg ↦ by
    rwa [← P.cancel_left_of_respectsIso g.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc]
  refine IsZariskiLocalAtSource.of_iSup_eq_top
    (fun b : Bool ↦ cond b i.opensRange j.opensRange) (by rw [iSup_bool_eq]; exact h) fun b ↦ ?_
  cases b
  exacts [key j hj, key i hi]

/-- **A Weierstrass cubic with invertible discriminant is smooth of relative dimension one over
its base** [Stacks, Tag 072S]. -/
@[stacks 072S "f_W is smooth of relative dimension one"]
theorem smoothOfRelativeDimension_planeCubicToSpec {R : Type u} [CommRing R]
    (W : WeierstrassCurve R) (hΔ : IsUnit W.Δ) :
    SmoothOfRelativeDimension 1 (planeCubicToSpec W) := by
  have : IsZariskiLocalAtSource (@SmoothOfRelativeDimension.{u} 1) :=
    HasRingHomProperty.instIsZariskiLocalAtSource
      (Q := RingHom.Locally (RingHom.IsStandardSmoothOfRelativeDimension 1))
  refine of_opensRange_sup_eq_top (P := @SmoothOfRelativeDimension.{u} 1) (PlaneCubic.chartZ W)
    (PlaneCubic.chartY W) ?_ ?_ ?_
  · rw [PlaneCubic.opensRange_chartZ, PlaneCubic.opensRange_chartY,
      PlaneCubic.basicOpen_two_sup_basicOpen_one]
  · rw [PlaneCubic.chartZ_planeCubicToSpec]
    exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} 1)).mpr
      (PlaneCubic.locally_isStandardSmoothOfRelativeDimension_coordinateRing W hΔ)
  · rw [PlaneCubic.chartY_planeCubicToSpec]
    exact (HasRingHomProperty.Spec_iff (P := @SmoothOfRelativeDimension.{u} 1)).mpr
      (PlaneCubic.locally_isStandardSmoothOfRelativeDimension_chartYRing W hΔ)

end WeierstrassCurve
