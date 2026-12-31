/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartIdealPowHomEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartIdealPowerFactorIso

/-!
# Morphisms from `ℐᵏ𝒢` at a chart and on its scheme

## Main definitions

* `chartIdealPowHomEquiv`: morphisms `(ℐᵏ𝒢)|_A ⟶ ℱ|_A` on the slice at an étale chart `A` are
  morphisms `Iᵏ · 𝒢|_A ⟶ ℱ|_A` on the scheme of `A`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01YB, 07UM
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (I : IdealSheaves B S hS X.1 X.2)
    (hIc : IsCartesianOnAffineCharts I.toSheafOfModules)
    (G F : Modules.{u, u} B S hS X.1 X.2)

/-- Morphisms `(ℐᵏ𝒢)|_A ⟶ ℱ|_A` of the restrictions to the slice at an étale chart `A` correspond to
morphisms from `Iᵏ` times the restriction of `𝒢` on the scheme of `A`. -/
def chartIdealPowHomEquiv (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hGq : G.IsQuasicoherentOnSite) (hFq : F.IsQuasicoherentOnSite) (k : ℕ)
    (hIGq : (idealPowModule I k G).IsQuasicoherentOnSite) (A : SmallEtale B S hS X.1) :
    ((idealPowModule I k G).over A ⟶ F.over A) ≃
      (DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
          (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
        chartPush B S hS X F A) :=
  ((chartSchemeModuleHomEquiv B S hS X (idealPowModule I k G) F hIGq hFq A).trans
      (Iso.homCongr (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G) hIGq A)
        (chartSchemeModuleIsoChartPush B S hS X F hFq A))).trans
    (Iso.homCongr (chartPushFactorIso B S hS X I hIc G hIq hGq A k)
      (Iso.refl (chartPush B S hS X F A)))

/-- The inverse of `chartIdealPowHomEquiv` is `chartAlpha`. -/
theorem chartIdealPowHomEquiv_symm_apply
    (hN : IsNoetherian B S hS X.1) (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hFq : F.IsQuasicoherentOnSite) (hG : IsCoherent B S hS X.1 X.2 G)
    (A : SmallEtale B S hS X.1) (k : ℕ)
    (φ : DCAG.AlgebraicGeometry.IdealPowerColimit.idealPowSmul
        (idealSheafDataOfChart B S hS X I hIc A) k (chartPush B S hS X G A) ⟶
      chartPush B S hS X F A) :
    (chartIdealPowHomEquiv B S hS X I hIc G F hIq hG.toIsQuasicoherentOnSite hFq k
        (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) A).symm φ =
      chartAlpha B S hS X I hIc G F hN hIq hFq hG A k φ := by
  refine congrArg (chartSchemeModuleHomEquiv B S hS X (idealPowModule I k G) F
    (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) hFq A).symm ?_
  change (chartSchemeModuleIsoChartPush B S hS X (idealPowModule I k G)
        (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) A).hom ≫
      ((chartPushFactorIso B S hS X I hIc G hIq hG.toIsQuasicoherentOnSite A k).hom ≫ φ ≫
        (Iso.refl (chartPush B S hS X F A)).inv) ≫
      (chartSchemeModuleIsoChartPush B S hS X F hFq A).inv = _
  rw [chartPushFactorIso_hom, Iso.refl_inv, Category.comp_id, Category.assoc]

/-- `chartAlpha` is bijective: every morphism `ℐᵏ𝒢|_A ⟶ ℱ|_A` of the restrictions to the slice of
the small étale site of `X` at an étale scheme chart comes from a unique morphism `Iᵏ · 𝒢|_A ⟶ ℱ|_A`
on the chart's scheme. -/
theorem bijective_chartAlpha
    (hN : IsNoetherian B S hS X.1) (hIq : I.toSheafOfModules.IsQuasicoherentOnSite)
    (hFq : F.IsQuasicoherentOnSite) (hG : IsCoherent B S hS X.1 X.2 G)
    (A : SmallEtale B S hS X.1) (k : ℕ) :
    Function.Bijective (chartAlpha B S hS X I hIc G F hN hIq hFq hG A k) :=
  have hfun : chartAlpha B S hS X I hIc G F hN hIq hFq hG A k =
      (chartIdealPowHomEquiv B S hS X I hIc G F hIq hG.toIsQuasicoherentOnSite hFq k
        (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) A).symm :=
    funext fun φ ↦
      (chartIdealPowHomEquiv_symm_apply B S hS X I hIc G F hN hIq hFq hG A k φ).symm
  hfun ▸ (chartIdealPowHomEquiv B S hS X I hIc G F hIq hG.toIsQuasicoherentOnSite hFq k
    (isQuasicoherentOnSite_idealPowModule B S hS X I G hN hIq hG k) A).symm.bijective

end AlgebraicGeometry.Space

end
