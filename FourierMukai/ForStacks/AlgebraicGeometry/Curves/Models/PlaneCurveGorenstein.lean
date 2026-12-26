/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Curves.Models.PlaneCurveCharts
public import FourierMukai.ForStacks.RingTheory.CompleteIntersection.Hypersurface
public import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.LocalCompleteIntersection

/-!
# Plane curves over a field are Gorenstein

A plane curve over a field is an effective Cartier divisor in the projective plane, hence
Gorenstein.

## Main results

* `Stacks.Models.PlaneCurveModel.isGorenstein_scheme`: the plane curve `V(F)` over a field is
  Gorenstein.

## References

* [Stacks Project, Tag 0BVA](https://stacks.math.columbia.edu/tag/0BVA)
-/

public noncomputable section

open CategoryTheory AlgebraicGeometry MvPolynomial

universe u

namespace Stacks.Models.PlaneCurveModel

attribute [local instance] MvPolynomial.gradedAlgebra

variable {k : Type u} [Field k] (F : MvPolynomial (Fin 3) k) {d : ℕ} (hF : F.IsHomogeneous d)

/-- **A plane curve over a field is Gorenstein.**  Let `F` be a form over a field such that some
coordinate is a nonzerodivisor modulo `F` and no dehomogenization of `F` is zero.  Then `V(F)` is
an effective Cartier divisor in the plane, hence a local complete intersection, hence Gorenstein
[Stacks, Tag 0BVA]. -/
theorem isGorenstein_scheme (j : Fin 3)
    (hj : ∀ x : MvPolynomial (Fin 3) k, F ∣ X j * x → F ∣ x)
    (h0 : ∀ l : Fin 3, Stacks.ProjectiveChart.dehomCoeff k l F ≠ 0) :
    AlgebraicGeometry.IsGorenstein (scheme F hF) := by
  have hft : LocallyOfFiniteType (toSpec F hF) := inferInstance
  have : IsLocallyNoetherian (scheme F hF) := LocallyOfFiniteType.isLocallyNoetherian (toSpec F hF)
  refine { toIsLocallyNoetherian := this, isGorensteinLocalRing := fun x ↦ ?_ }
  obtain ⟨l, hl⟩ := TopologicalSpace.Opens.mem_iSup.1
    ((iSup_chart_eq_top F hF).symm ▸ TopologicalSpace.Opens.mem_top x)
  have hU := isAffineOpen_chart F hF l
  let e := chartEquivOfDvd F hF j hj l
  have hlci := RingHom.isLocalCompleteIntersection_of_ker_eq_span_singleton
    (e.toRingHom.comp ((Ideal.Quotient.mk _).comp C)) (e.toRingHom.comp (Ideal.Quotient.mk _))
    (e.surjective.comp Ideal.Quotient.mk_surjective) rfl
    (mem_nonZeroDivisors_of_ne_zero (h0 l))
    ((RingHom.ker_comp_of_injective _ e.injective).trans Ideal.mk_ker)
  have : IsNoetherianRing Γ(scheme F hF, chart F hF l) :=
    IsLocallyNoetherian.component_noetherian ⟨_, hU⟩
  have hG := Dualizing.isGorensteinRing_of_isLocalCompleteIntersection _ hlci
    (Dualizing.IsRegularRing.isGorensteinRing k)
  let p := (hU.primeIdealOf ⟨x, hl⟩).asIdeal
  let _ : Algebra Γ(scheme F hF, chart F hF l) ((scheme F hF).presheaf.stalk x) :=
    (scheme F hF).presheaf.algebra_section_stalk ⟨x, hl⟩
  have : IsLocalization.AtPrime ((scheme F hF).presheaf.stalk x) p :=
    hU.isLocalization_stalk ⟨x, hl⟩
  exact (Stacks.Duality.isGorensteinLocalRing_ringEquiv_iff (IsLocalization.algEquiv p.primeCompl
    ((scheme F hF).presheaf.stalk x) (Localization.AtPrime p)).toRingEquiv).2 (hG p)

end Stacks.Models.PlaneCurveModel
