/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.PartnersEquivalence
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Basic

/-!
# Fourier–Mukai kernels on bounded coherent and on quasi-coherent objects

For proper morphisms `f_i : Y_i ⟶ S'` of Noetherian algebraic spaces and
`E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`, the integral transform `Φ_E` restricts to an equivalence on `D^b_coh`
if and only if it is an equivalence on `D_qc` ([GL26, Remark 10.10]).  So Fourier–Mukai partners can
be defined by an equivalence on `D^b_coh`, as in [GL26b, Section 2], or on `D_qc`, as in [GL26].

## Main results

* `DCAG.Invariance.isFourierMukaiKernel_iff_isEquivalenceOn_dqc`: the equivalence for
  one kernel.
* `DCAG.Invariance.exists_isFourierMukaiKernel_iff_areFourierMukaiPartners`: the two
  definitions of partners agree.
* `DCAG.Invariance.IsFourierMukaiKernel.diagKernel`: the direct image of the structure
  sheaf along the diagonal.

## References

* [GL26b, Section 2]
* [GL26, Remark 10.10]
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries

namespace DCAG.Invariance

open DCAG.IntegralTransform

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- For proper morphisms to a Noetherian algebraic space, an object `E ∈ D^b_coh(Y₁ ×_{S'} Y₂)`
defines an equivalence on `D^b_coh` if and only if it defines one on `D_qc`
([GL26, Remark 10.10]). -/
theorem isFourierMukaiKernel_iff_isEquivalenceOn_dqc
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} :
    IsFourierMukaiKernel f₁ f₂ E ↔
      DbCoh _ E ∧ IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ E) := by
  have hY₁ := BaseChange.isNoetherianSpace_of_isProperHom f₁ hS' hf₁
  have hY₂ := BaseChange.isNoetherianSpace_of_isProperHom f₂ hS' hf₂
  have hW := BaseChange.isNoetherianSpace_of_isProperHom (pullback.snd f₁ f₂) hY₂
    (BaseChange.isProperHom_snd hf₁)
  have key (hE : DbCoh _ E) : IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ E) ↔
      IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E) :=
    (isEquivalenceOn_transformOver_tfae f₁ f₂ hY₁ hY₂ hf₁ hf₂
      (BaseChange.dminusCoh_of_isPseudoCoherent hW hE.dqc hE.isPseudoCoherent)).out 1 3
  exact ⟨fun h ↦ ⟨h.dbCoh, (key h.dbCoh).2 h.isEquivalenceOn⟩, fun h ↦ ⟨h.1, (key h.1).1 h.2⟩⟩

/-- A Fourier–Mukai kernel defines an equivalence on `D_qc`. -/
theorem IsFourierMukaiKernel.isEquivalenceOn_dqc
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (h : IsFourierMukaiKernel f₁ f₂ E) :
    IsEquivalenceOn (Dqc Y₁) (Dqc Y₂) (transformOver f₁ f₂ E) :=
  ((isFourierMukaiKernel_iff_isEquivalenceOn_dqc hS' hf₁ hf₂).1 h).2

/-- **Fourier–Mukai partners, defined on `D^b_coh` or on `D_qc`.**  For proper morphisms to a
Noetherian algebraic space `S'`, some kernel in `D^b_coh(Y₁ ×_{S'} Y₂)` gives an equivalence on
`D^b_coh` ([GL26b, Section 2]) if and only if some such kernel gives one on `D_qc`
(`Openness.AreFourierMukaiPartners`, [GL26]). -/
theorem exists_isFourierMukaiKernel_iff_areFourierMukaiPartners
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) :
    (∃ E, IsFourierMukaiKernel f₁ f₂ E) ↔ Openness.AreFourierMukaiPartners f₁ f₂ :=
  (exists_congr fun _ ↦ isFourierMukaiKernel_iff_isEquivalenceOn_dqc hS' hf₁ hf₂).trans
    Openness.areFourierMukaiPartners_iff.symm

/-- **The kernel of the identity functor**: for a proper morphism `f : Y ⟶ S'` to a Noetherian
algebraic space, the direct image of `𝒪_Y` along the diagonal is a Fourier–Mukai kernel. -/
theorem IsFourierMukaiKernel.diagKernel {f : Y₁ ⟶ S'}
    (hS' : IsNoetherianSpace S') (hf : IsProperHom f) :
    IsFourierMukaiKernel f f (IntegralTransform.diagKernel f) :=
  (isFourierMukaiKernel_iff_isEquivalenceOn_dqc hS' hf hf).2
    ⟨IntegralTransform.dbCoh_diagKernel hS' hf, Openness.isEquivalenceOn_dqc_of_iso (𝟭 _)
      (Functor.leftUnitor _ ≪≫
        (IntegralTransform.nonempty_transformOver_diagKernel_iso f hf).some.symm)⟩

end DCAG.Invariance
