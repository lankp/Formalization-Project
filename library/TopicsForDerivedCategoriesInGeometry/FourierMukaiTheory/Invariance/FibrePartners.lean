/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Basic
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.NoetherianBaseChange
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.DescentAscent
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.RelativelyPerfectFree
public import TriangulatedCategories.Basic

/-!
# The fibres of Fourier–Mukai partners are partners

Let $f_i \colon Y_i \to S$, $i = 1, 2$, be proper flat morphisms to a Noetherian algebraic space
which are Fourier–Mukai $S$-partners.  For every morphism $\operatorname{Spec}(K) \to S$ from the
spectrum of a field, the fibres are Fourier–Mukai $K$-partners.

## Main results

* `DCAG.Invariance.dbCoh_baseChangeKernel_and_isEquivalenceOn_transformOver`: the fibres are
  partners.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 1.4, proof.
* [GL26] C. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*,
  Remarks 2.7 and 4.2, Corollary 6.18, Theorem 10.13.
* [Stacks] The Stacks Project, Tag 08H4.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.AlgebraicSpace

universe u

namespace DCAG.Invariance

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS} {f₁ : Y₁ ⟶ S'} {f₂ : Y₂ ⟶ S'}

/-- **The fibres of Fourier–Mukai partners are Fourier–Mukai partners** ([Lan26k, Corollary 1.4,
proof]).  For $E \in D^b_{\operatorname{coh}}(Y_1 \times_S Y_2)$ inducing an equivalence and a
morphism $t \colon \operatorname{Spec}(K) \to S$ from the spectrum of a field, the pullback
$\mathbf{L}(t')^*E$ to $(Y_1 \times_S \operatorname{Spec}(K)) \times_K
(Y_2 \times_S \operatorname{Spec}(K))$ is in $D^b_{\operatorname{coh}}$ and induces an
equivalence.

The kernel is relatively perfect over both factors (`isRelPerfOver_of_isEquivalenceOn`), and so is
its base change (`isRelPerfOver_baseChangeKernel_of_isNoetherianSpace`), which is pseudo-coherent
and hence in $D^b_{\operatorname{coh}}$; for such kernels being an equivalence passes to the base
change (`tfae_descentAscent`, [GL26, Theorem 10.13]). -/
theorem dbCoh_baseChangeKernel_and_isEquivalenceOn_transformOver
    (hS' : IsNoetherianSpace S') (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁)
    (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂) {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) (s : Representative S') :
    DbCoh _ (IntegralTransform.baseChangeKernel f₁ f₂ s.hom E) ∧
      IsEquivalenceOn (DbCoh (pullback f₁ s.hom)) (DbCoh (pullback f₂ s.hom))
        (transformOver (pullback.snd f₁ s.hom) (pullback.snd f₂ s.hom)
          (IntegralTransform.baseChangeKernel f₁ f₂ s.hom E)) := by
  have hT : IsNoetherianSpace s.space :=
    isNoetherianSpace_fieldSpace (hk := s.contained) (σ := s.toBase) (hS := hS)
  obtain ⟨h₁, h₂⟩ := isRelPerfOver_of_isEquivalenceOn_dbCoh hS' hf₁ hf₂ hE hΦ
  refine ⟨dbCoh_iff.2 ⟨RelativelyPerfect.dbqc_of_isRelativelyPerfect _
    (BaseChange.isRelPerfOverSnd_baseChangeKernel_of_isNoetherianSpace f₁ f₂ s.hom hS' hT hf₁
      hfl₁
      hf₂ h₂), isPseudoCoherent_smallEtaleDerivedModulePullback (cubeMap f₁ f₂ s.hom) E
        hE.isPseudoCoherent⟩, ?_⟩
  have h := Equivalence.tfae_descentAscent f₁ f₂ hS' hf₁ hfl₁
    hf₂ hfl₂ E hE.dqc hE.isPseudoCoherent h₁ h₂ true
  simp only [ffOrEquivOn_true] at h
  have hb := (h.out 1 2).1 hΦ
  rw [← IntegralTransform.fibreTransform_eq]
  exact hb _ s.hom hT (Representative.isQuasiAffineHom_hom hS'.2.1 s)

end DCAG.Invariance
