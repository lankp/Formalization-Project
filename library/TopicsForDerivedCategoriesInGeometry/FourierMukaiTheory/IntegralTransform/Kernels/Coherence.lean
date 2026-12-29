/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Coherence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Characterizations
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Convolution
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.ProperPushforward

/-!
# Coherence of the diagonal kernel and of convolutions

Over a Noetherian algebraic space `S'`, for proper morphisms `f_i : Y_i ⟶ S'`:

* the kernel `RΔ_*𝒪_Y` of the identity (GL26 Lemma 2.25) lies in `D^b_coh(Y ×_{S'} Y)`
  (Stacks 08GK: the diagonal of a proper morphism is proper);
* the convolution `K₂ ⋆ K₁` of kernels `K₁ ∈ D^-_coh(Y₁ ×_{S'} Y₂)`, `K₂ ∈ D^-_coh(Y₂ ×_{S'} Y₃)`
  lies in `D^-_coh(Y₁ ×_{S'} Y₃)` (Stacks 08H4, 09J9, 0D0R), as used in GL26 Remark 2.27
  (`rem:FMP_is_equivalence_relation`).

## Main results

* `dbCoh_diagKernel`: `RΔ_*𝒪_Y ∈ D^b_coh(Y ×_{S'} Y)`.
* `dminusCoh_convolution`: `K₂ ⋆ K₁ ∈ D^-_coh(Y₁ ×_{S'} Y₃)`.

## References

* [GL26] Lemma 2.25, Remark 2.27.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 04Y0, 08GK, 08H4, 08IK, 09J9, 0D0R.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.IntegralTransform

open DCAG.AlgebraicSpace DCAG.Examples

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS}

/-- **The kernel of the identity is bounded coherent**: for `f : Y ⟶ S'` proper with `S'`
Noetherian, `RΔ_*𝒪_Y ∈ D^b_coh(Y ×_{S'} Y)` (Stacks 08GK, `BaseChange.dbCoh_push_of_isProper`; the
diagonal of `f` is proper, Stacks 04Y0). -/
theorem dbCoh_diagKernel (hS' : IsNoetherianSpace S') {f : Y ⟶ S'} (hf : IsProperHom f) :
    DbCoh (pullback f f) (diagKernel f) := by
  have hY := BaseChange.isNoetherianSpace_of_isProperHom f hS' hf
  exact BaseChange.dbCoh_push_of_isProper
    (pullback.diagonal f)
    (BaseChange.isNoetherianSpace_of_isProperHom (pullback.fst f f) hY
      (BaseChange.isProperHom_fst hf))
    (Elliptic.isProperHom_diagonal f hf) (Elliptic.dbCoh_structureObj Y)

/-- **The convolution of `D^-_coh` kernels is in `D^-_coh`**: for `f_i : Y_i ⟶ S'` proper with
`S'` Noetherian, `K₁ ∈ D^-_coh(Y₁ ×_{S'} Y₂)` and `K₂ ∈ D^-_coh(Y₂ ×_{S'} Y₃)`,
`K₂ ⋆ K₁ = Rp₁₃_*(Lp₁₂^*K₁ ⊗^L Lp₂₃^*K₂) ∈ D^-_coh(Y₁ ×_{S'} Y₃)`: pullbacks and derived tensor
products of pseudo-coherent objects are pseudo-coherent (Stacks 08H4, 09J9), and so is their
pushforward along the proper `p₁₃` (Stacks 0D0R); on Noetherian spaces pseudo-coherence is
`D^-_coh` (Stacks 08IK). -/
theorem dminusCoh_convolution (hS' : IsNoetherianSpace S') {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}
    {f₃ : Y₃ ⟶ S'} (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hf₃ : IsProperHom f₃)
    {K₁ : D B S hS (pullback f₁ f₂)} {K₂ : D B S hS (pullback f₂ f₃)}
    (hK₁ : DminusCoh _ K₁) (hK₂ : DminusCoh _ K₂) :
    DminusCoh _ (convolution f₁ f₂ f₃ K₁ K₂) := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hY₁₂ := BaseChange.isNoetherianSpace_of_isProperHom _ hY₁
    (BaseChange.isProperHom_fst (f₁ := f₁) hf₂)
  have hY₂₃ := BaseChange.isNoetherianSpace_of_isProperHom _ hY₂
    (BaseChange.isProperHom_fst (f₁ := f₂) hf₃)
  have hY₁₃ := BaseChange.isNoetherianSpace_of_isProperHom _ hY₁
    (BaseChange.isProperHom_fst (f₁ := f₁) hf₃)
  have hp : IsProperHom (p₁₃ f₁ f₂ f₃) :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback (isPullback_triple f₁ f₂ f₃) hf₂
  have hq₁ := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (p₁₂ f₁ f₂ f₃) _
    (BaseChange.dqc_of_dminusCoh hK₁)
  have hq₂ := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (p₂₃ f₁ f₂ f₃) _
    (BaseChange.dqc_of_dminusCoh hK₂)
  have hMq := qcohDerived_smallEtaleDerivedTensor _ _ _ hq₁ hq₂
  have hM := RelativelyQuasiPerfect.isPseudoCoherent_tensorObj
    (isPseudoCoherent_smallEtaleDerivedModulePullback (p₁₂ f₁ f₂ f₃) _
      (BaseChange.isPseudoCoherent_of_dminusCoh hY₁₂ hK₁))
    (isPseudoCoherent_smallEtaleDerivedModulePullback (p₂₃ f₁ f₂ f₃) _
      (BaseChange.isPseudoCoherent_of_dminusCoh hY₂₃ hK₂))
  rw [convolution_eq]
  exact BaseChange.dminusCoh_of_isPseudoCoherent hY₁₃
    (qcohDerived_derivedModulePushforward_obj B S hS _ (isQuasiCompact_of_isProper hp)
      (isQuasiSeparated_of_isProper hp) _ hMq)
    (Openness.isPseudoCoherent_push_of_isProper _ hY₁₃ hp hMq hM)

end DCAG.IntegralTransform
