/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import StacksFrontier.AlgebraicGeometry.Curves.Models.PlaneCurveModel

/-!
# Charts of a plane curve over a Noetherian ring

Let `R` be a Noetherian ring, `F ∈ R[T₀, T₁, T₂]` homogeneous and
`V(F) = Proj (R[T₀, T₁, T₂]/(F))`.  AxiomMath computes the charts of `V(F)` when `R` is a unique
factorization domain and some coordinate does not divide `F`.  The computation holds over every
Noetherian ring as soon as some coordinate is a nonzerodivisor modulo `F`, which is what makes
the ideal `(F)` saturated.

## Main definitions

* `Stacks.Models.PlaneCurveModel.chartEquivOfDvd`: the ring of the chart `V(F) ∩ D₊(Tₖ)` is
  `R[Y₀, Y₁]/(F(Tₖ = 1))`.

## Main results

* `Stacks.Models.PlaneCurveModel.idealOfClosedSubscheme_embedding_of_dvd`: the homogeneous ideal
  of `V(F)` is `(F)`.
* `Stacks.Models.PlaneCurveModel.locallyOfFinitePresentation_toSpec_of_dvd`: `V(F)` is locally of
  finite presentation over `R`.
* `Stacks.Models.PlaneCurveModel.hasRingHomProperty_toSpec_of_dvd`: a property of the structure
  morphism that is local for ring maps is checked on the three charts.

## References

* [Stacks Project, Tag 0BXK](https://stacks.math.columbia.edu/tag/0BXK)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (idealOfClosedSubscheme)

universe u

namespace Stacks.Models.PlaneCurveModel

attribute [local instance] MvPolynomial.gradedAlgebra

variable {R : Type u} [CommRing R] [IsNoetherianRing R] (F : MvPolynomial (Fin 3) R) {d : ℕ}
  (hF : F.IsHomogeneous d)

/-- **The homogeneous ideal of `V(F)` is `(F)`** as soon as some coordinate is a nonzerodivisor
modulo `F` [Stacks, Tag 0BXK]. -/
theorem idealOfClosedSubscheme_embedding_of_dvd (j : Fin 3)
    (hj : ∀ x : MvPolynomial (Fin 3) R, F ∣ X j * x → F ∣ x) :
    idealOfClosedSubscheme (homogeneousSubmodule (Fin 3) R) (embedding F hF) =
      Ideal.span {F} := by
  refine AlgebraicGeometry.ProjectiveSpectrum.Proj.idealOfClosedSubscheme_projMap_quotientMk_eq
    _ (equationIdeal F hF) _ (adjoin_homogeneousSubmodule_one_eq_top (Fin 3) R) ?_
  rintro x ⟨N, hN⟩
  have hXN : (X j : MvPolynomial (Fin 3) R) ^ N ∈ homogeneousSubmodule (Fin 3) R N := by
    rw [mem_homogeneousSubmodule]
    simpa using (isHomogeneous_X R j).pow N
  have h := hN _ hXN
  rw [toIdeal_equationIdeal, Ideal.mem_span_singleton] at h ⊢
  clear hN hXN
  induction N with
  | zero => simpa using h
  | succ N ih => exact ih (hj _ (by rwa [← mul_assoc, ← pow_succ']))

/-- **The ring of the chart `V(F) ∩ D₊(Tₖ)` is `R[Y₀, Y₁]/(F(Tₖ = 1))`** as soon as some
coordinate is a nonzerodivisor modulo `F`. -/
def chartEquivOfDvd (j : Fin 3) (hj : ∀ x : MvPolynomial (Fin 3) R, F ∣ X j * x → F ∣ x)
    (k : Fin 3) :
    (MvPolynomial (Fin 2) R ⧸ Ideal.span {Stacks.ProjectiveChart.dehomCoeff R k F}) ≃+*
      Γ(scheme F hF, chart F hF k) :=
  Stacks.ProjectiveChart.chartQuotientEquiv (embedding F hF) k F
    (mem_homogeneousSubmodule_smul_one F hF)
    (idealOfClosedSubscheme_embedding_of_dvd F hF j hj)

/-- The isomorphism `chartEquivOfDvd` carries the class of a constant `C r` to the pullback of `r`
along the structure morphism. -/
theorem chartEquivOfDvd_mk_C (j : Fin 3)
    (hj : ∀ x : MvPolynomial (Fin 3) R, F ∣ X j * x → F ∣ x) (k : Fin 3) (r : R) :
    chartEquivOfDvd F hF j hj k (Ideal.Quotient.mk _ (C r)) =
      ((toSpec F hF).appLE ⊤ (chart F hF k) le_top).hom
        ((Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom r) := by
  rw [chartEquivOfDvd, Stacks.ProjectiveChart.chartQuotientEquiv_mk]
  exact Stacks.ProjectiveChart.chartPresentation_C (embedding F hF) k r

/-- The structure morphism of `V(F)` is locally of finite presentation as soon as some coordinate
is a nonzerodivisor modulo `F`. -/
theorem locallyOfFinitePresentation_toSpec_of_dvd (j : Fin 3)
    (hj : ∀ x : MvPolynomial (Fin 3) R, F ∣ X j * x → F ∣ x) :
    LocallyOfFinitePresentation (toSpec F hF) :=
  Stacks.ProjectiveChart.locallyOfFinitePresentation_toSpec (embedding F hF) F
    (mem_homogeneousSubmodule_smul_one F hF)
    (idealOfClosedSubscheme_embedding_of_dvd F hF j hj)

/-- **A property of the structure morphism checked on the three charts.**  Let `P` be a property
of morphisms given affine-locally by the property `Q` of ring maps, and let some coordinate be a
nonzerodivisor modulo `F`.  If `Q` holds for each of the `R`-algebras
`R[Y₀, Y₁]/(F(Tₖ = 1))`, then `P` holds for `V(F) ⟶ Spec R`. -/
theorem hasRingHomProperty_toSpec_of_dvd {P : MorphismProperty Scheme.{u}}
    {Q : ∀ {A B : Type u} [CommRing A] [CommRing B], (A →+* B) → Prop} [HasRingHomProperty P Q]
    (j : Fin 3) (hj : ∀ x : MvPolynomial (Fin 3) R, F ∣ X j * x → F ∣ x)
    (hQ : ∀ k : Fin 3, Q (algebraMap R
      (MvPolynomial (Fin 2) R ⧸ Ideal.span {Stacks.ProjectiveChart.dehomCoeff R k F}))) :
    P (toSpec F hF) := by
  have hiso := (HasRingHomProperty.isLocal_ringHomProperty P).respectsIso
  refine HasRingHomProperty.of_iSup_eq_top (P := P) (Q := Q)
    (fun l : Fin 3 ↦ ⟨chart F hF l, isAffineOpen_chart F hF l⟩)
    (iSup_chart_eq_top F hF) fun l ↦ ?_
  set ψ := ((toSpec F hF).appLE ⊤ (chart F hF l) le_top).hom
  set e : R ≃+* Γ(Spec (CommRingCat.of R), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of R)).symm.commRingCatIsoToRingEquiv
  have hcomp : ψ.comp e.toRingHom = (chartEquivOfDvd F hF j hj l).toRingHom.comp
      (algebraMap R (MvPolynomial (Fin 2) R ⧸
        Ideal.span {Stacks.ProjectiveChart.dehomCoeff R l F})) := by
    ext r
    exact (chartEquivOfDvd_mk_C F hF j hj l r).symm
  have h1 : Q (ψ.comp e.toRingHom) := by
    rw [hcomp]
    exact hiso.1 _ _ (hQ l)
  have h2 := hiso.2 (ψ.comp e.toRingHom) e.symm h1
  rwa [RingHom.comp_assoc, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
    RingHom.ext fun x ↦ e.apply_symm_apply x, RingHom.comp_id] at h2

end Stacks.Models.PlaneCurveModel
