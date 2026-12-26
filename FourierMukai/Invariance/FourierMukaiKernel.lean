/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Invariance.Defs
import FourierMukai.Invariance.RelativelyPerfectFree
import FourierMukai.Openness.PartnersEquivalence

/-!
# Fourier–Mukai kernels on bounded coherent and on quasi-coherent objects

For proper morphisms `f_i : Y_i ⟶ S'` of Noetherian algebraic spaces and
`E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, the integral transform `Φ_E` restricts to an equivalence on `D^b_coh`
if and only if it is an equivalence on `D_qc` ([GL26, Remark 10.10]).  So the Fourier–Mukai
partners of [GL26b] are those of [GL26].

## Main results

* `FourierMukai.Invariance.isFourierMukaiKernel_iff_isEquivalenceOn_dqc`: the equivalence for
  one kernel.
* `FourierMukai.Invariance.exists_isFourierMukaiKernel_iff_areFourierMukaiPartners`: the two
  definitions of partners agree.
* `FourierMukai.Invariance.IsFourierMukaiKernel.diagKernel`: the direct image of the structure
  sheaf along the diagonal.

## References

* [GL26b, Section 2]
* [GL26, Remark 10.10]
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries

namespace FourierMukai.Invariance

open FourierMukai.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- For proper morphisms to a Noetherian algebraic space, an object `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`
defines an equivalence on `D^b_coh` if and only if it defines one on `D_qc`
([GL26, Remark 10.10]). -/
theorem isFourierMukaiKernel_iff_isEquivalenceOn_dqc {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} :
    IsFourierMukaiKernel f₁ f₂ E ↔
      DbCoh _ E ∧ IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ E) := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom hZ f₂ hS' hf₂
  have hW := BaseChange.isNoetherianSpace_of_isProperHom hZ (pullback.snd f₁ f₂) hY₂
    (BaseChange.isProperHom_snd hf₁)
  have key (hE : DbCoh _ E) : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ E) ↔
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E) :=
    (isEquivalenceOn_transformOver_tfae hZ f₁ f₂ hY₁ hY₂ hf₁ hf₂
      (BaseChange.dminusCoh_of_isPseudoCoherent hZ hW hE.1.2 hE.2)).out 1 3
  exact ⟨fun h ↦ ⟨h.dbCoh, (key h.dbCoh).2 h.isEquivalenceOn⟩, fun h ↦ ⟨h.1, (key h.1).1 h.2⟩⟩

/-- A Fourier–Mukai kernel defines an equivalence on `D_qc`. -/
theorem IsFourierMukaiKernel.isEquivalenceOn_dqc {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (h : IsFourierMukaiKernel f₁ f₂ E) :
    IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ E) :=
  ((isFourierMukaiKernel_iff_isEquivalenceOn_dqc hS' hf₁ hf₂).1 h).2

/-- **The definitions of Fourier–Mukai partners of [GL26b] and of [GL26] agree** for proper
morphisms to a Noetherian algebraic space. -/
theorem exists_isFourierMukaiKernel_iff_areFourierMukaiPartners {hZ : B.Contains (⊤_ Scheme.{u})}
    (hS' : IsNoetherianSpace hZ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    (∃ E, IsFourierMukaiKernel f₁ f₂ E) ↔ Openness.AreFourierMukaiPartners f₁ f₂ :=
  exists_congr fun _ ↦ isFourierMukaiKernel_iff_isEquivalenceOn_dqc hS' hf₁ hf₂

/-- **The kernel of the identity functor**: for a proper morphism `f : Y ⟶ S'` to a Noetherian
algebraic space, the direct image of `𝒪_Y` along the diagonal is a Fourier–Mukai kernel. -/
theorem IsFourierMukaiKernel.diagKernel {hZ : B.Contains (⊤_ Scheme.{u})} {f : Y₁ ⟶ S'}
    (hS' : IsNoetherianSpace hZ S') (hf : IsProperHom f) :
    IsFourierMukaiKernel f f (IntegralTransform.diagKernel f) :=
  (isFourierMukaiKernel_iff_isEquivalenceOn_dqc hS' hf hf).2
    ⟨IntegralTransform.dbCoh_diagKernel hS' hf, Openness.isEquivalenceOn_dqc_of_iso (𝟭 _)
      (Functor.leftUnitor _ ≪≫
        (IntegralTransform.nonempty_transformOver_diagKernel_iso f hf).some.symm)⟩

end FourierMukai.Invariance
