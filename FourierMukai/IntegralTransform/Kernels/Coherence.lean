/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.BaseChange.BoundedCoherent.Discharge
import FourierMukai.Examples.EllipticFibration.Coherence
import FourierMukai.IntegralTransform.Kernels.Convolution
import FourierMukai.Openness.RelativelyPerfectFreeQcDischarge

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
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace RelativeFM.SpacesVerified

open RelativeFM.Spaces RelativeFM.Spaces.Kernels RelativeFM.Spaces.Statements

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {hZ : B.Contains (⊤_ Scheme.{u})} {S' Y Y₁ Y₂ Y₃ : AlgebraicSpaces B S hS}

/-- **The kernel of the identity is bounded coherent**: for `f : Y ⟶ S'` proper with `S'`
Noetherian, `RΔ_*𝒪_Y ∈ D^b_coh(Y ×_{S'} Y)` (Stacks 08GK, `Dbcoh.dbCoh_push_of_isProper`; the
diagonal of `f` is proper, Stacks 04Y0). -/
theorem dbCoh_diagKernel (hS' : IsNoetherianSpace hZ S') {f : Y ⟶ S'} (hf : IsProperHom f) :
    DbCoh (pullback f f) (diagKernel f) := by
  have hY := Dbcoh.isNoetherianSpace_of_isProperHom (properNoetherian B S hS) hZ f hS' hf
  exact Dbcoh.dbCoh_push_of_isProper (properness08GK B S hS) (properFiniteTypeSupport B S hS)
    (coherentFiniteType B S hS) (properNoetherian B S hS) hZ (pullback.diagonal f)
    (Dbcoh.isNoetherianSpace_of_isProperHom (properNoetherian B S hS) hZ (pullback.fst f f) hY
      (Dbcoh.isProperHom_fst hf))
    (Elliptic.isProperHom_diagonal f hf) (Elliptic.dbCoh_structureObj Y)

/-- **The convolution of `D^-_coh` kernels is in `D^-_coh`**: for `f_i : Y_i ⟶ S'` proper with
`S'` Noetherian, `K₁ ∈ D^-_coh(Y₁ ×_{S'} Y₂)` and `K₂ ∈ D^-_coh(Y₂ ×_{S'} Y₃)`,
`K₂ ⋆ K₁ = Rp₁₃_*(Lp₁₂^*K₁ ⊗^L Lp₂₃^*K₂) ∈ D^-_coh(Y₁ ×_{S'} Y₃)`: pullbacks and derived tensor
products of pseudo-coherent objects are pseudo-coherent (Stacks 08H4, 09J9), and so is their
pushforward along the proper `p₁₃` (Stacks 0D0R); on Noetherian spaces pseudo-coherence is
`D^-_coh` (Stacks 08IK). -/
theorem dminusCoh_convolution (hS' : IsNoetherianSpace hZ S') {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}
    {f₃ : Y₃ ⟶ S'} (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hf₃ : IsProperHom f₃)
    {K₁ : D B S hS (pullback f₁ f₂)} {K₂ : D B S hS (pullback f₂ f₃)}
    (hK₁ : DminusCoh _ K₁) (hK₂ : DminusCoh _ K₂) :
    DminusCoh _ (convolution f₁ f₂ f₃ K₁ K₂) := by
  have hN := properNoetherian B S hS
  have hY₁ := Dbcoh.isNoetherianSpace_of_isProperHom hN hZ f₁ hS' hf₁
  have hY₂ := Dbcoh.isNoetherianSpace_of_isProperHom hN hZ f₂ hS' hf₂
  have hY₁₂ := Dbcoh.isNoetherianSpace_of_isProperHom hN hZ _ hY₁
    (Dbcoh.isProperHom_fst (f₁ := f₁) hf₂)
  have hY₂₃ := Dbcoh.isNoetherianSpace_of_isProperHom hN hZ _ hY₂
    (Dbcoh.isProperHom_fst (f₁ := f₂) hf₃)
  have hY₁₃ := Dbcoh.isNoetherianSpace_of_isProperHom hN hZ _ hY₁
    (Dbcoh.isProperHom_fst (f₁ := f₁) hf₃)
  have hp : IsProperHom (p₁₃ f₁ f₂ f₃) :=
    (isProper_isStableUnderBaseChange B S hS).of_isPullback (isPullback_triple f₁ f₂ f₃) hf₂
  have hT := Dbcoh.isNoetherianSpace_of_isProperHom hN hZ _ hY₁₃ hp
  have hq₁ := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (p₁₂ f₁ f₂ f₃) _
    (Properness.dqc_of_dminusCoh hK₁)
  have hq₂ := derivedQuasicoherent_smallEtaleDerivedModulePullback B S hS (p₂₃ f₁ f₂ f₃) _
    (Properness.dqc_of_dminusCoh hK₂)
  have hMq := qcohDerived_smallEtaleDerivedTensor _ _ _ hq₁ hq₂
  have hM := Dbcoh.isPseudoCoherent_tensorObj hZ hT (tensorIsLE B S hS)
    (perfectTensorPseudoCoherent B S hS) hq₁
    (isPseudoCoherent_smallEtaleDerivedModulePullback _ _
      (Properness.isPseudoCoherent_of_dminusCoh (properness08IK B S hS) hZ hY₁₂ hK₁)) hq₂
    (isPseudoCoherent_smallEtaleDerivedModulePullback _ _
      (Properness.isPseudoCoherent_of_dminusCoh (properness08IK B S hS) hZ hY₂₃ hK₂))
  exact Properness.dminusCoh_of_isPseudoCoherent (properness08IK B S hS) hZ hY₁₃
    (qcohDerived_derivedModulePushforward_obj B S hS _ (isQuasiCompact_of_isProper hp)
      (isQuasiSeparated_of_isProper hp) _ hMq)
    (isPseudoCoherent_push_of_isProper_unconditional hZ _ hY₁₃ hp hMq hM)

end RelativeFM.SpacesVerified
