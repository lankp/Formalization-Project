/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.MeromorphicGenericPointDecomposition.Basic
public import SchemeTheory.ConstructionsOfSchemes.TwistPullbackChart.Chart
public import SchemeTheory.CohomologyOfSchemes.CohomologyFinitenessResolution.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.AwayMonomialBasis
public import Preliminaries.CohomologyOfSheaves.Leray.BaseVanishingCollapse
public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.BaseChange.BoundedCoherent.Triangulated
public import TopicsForDerivedCategoriesInGeometry.BaseChange.BoundedCoherent.PreservationCriterion
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Induced
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Transport
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.CubeComposition

/-!
# Relative perfectness of a kernel and the transform in the other direction

Let `f_i : Y_i ⟶ S'` be proper morphisms to a Noetherian algebraic space and
`K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If the integral transform `Rp₁_*(Lp₂^*(-) ⊗^L K)` from `Y₂` to `Y₁`
preserves `D^b_coh` and `Perf`, then `K` is relatively perfect over each `Y_i`.  This is
[GL26, Corollary 1.4] with the roles of the two factors exchanged.

## Main results

* `DCAG.SingularityCategory.isRelPerfOver_of_spanTransform_preserves`.

## References

* [GL26, Corollary 1.4].

## Tags

integral transform, relatively perfect, bounded coherent, perfect complex
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.SingularityCategory

open DCAG.AlgebraicSpace DCAG.BaseChange DCAG.IntegralTransform
  DCAG.Openness DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {S' Y₁ Y₂ : AlgebraicSpaces B S hS} (f₁ : Y₁ ⟶ S')
  (f₂ : Y₂ ⟶ S')

/-- Let `f_i : Y_i ⟶ S'` be proper with `S'` Noetherian and `K ∈ D^b_coh(Y₁ ×_{S'} Y₂)`.  If the
integral transform from `Y₂` to `Y₁` with kernel `K` preserves `D^b_coh` and `Perf`, then `K` is
relatively perfect over each `Y_i` ([GL26, Corollary 1.4]). -/
theorem isRelPerfOver_of_spanTransform_preserves (hS' : IsNoetherianSpace S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) {K : D B S hS (pullback f₁ f₂)}
    (hK : DbCoh _ K)
    (hb : DbCoh Y₂ ≤
      (DbCoh Y₁).inverseImage (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) K))
    (hp : Perf Y₂ ≤
      (Perf Y₁).inverseImage (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂) K)) :
    IsRelPerfOverFst f₁ f₂ K ∧ IsRelPerfOverSnd f₁ f₂ K := by
  let σ := pullbackSymmetry f₂ f₁
  let e := spanTransformIsoTransformOverSymm f₁ f₂ K
  have hK' : DbCoh _ ((pull σ.hom).obj K) := dbCoh_pull_iso σ hK
  have hW := isNoetherianSpace_of_isProperHom _
    (isNoetherianSpace_of_isProperHom f₂ hS' hf₂) (isProperHom_fst (f₁ := f₂) hf₁)
  have h := isRelativelyPerfect_iff_transformOver_preserves f₂ f₁ hS' hf₂ hf₁ _
    (BaseChange.dminusCoh_of_isPseudoCoherent hW hK'.dqc hK'.isPseudoCoherent)
  have h₂ := h.1.2 fun A hA ↦ (DbCoh Y₁).prop_of_iso (e.app A).symm (hb A hA)
  have h₁ := h.2.2 fun A hA ↦ (Perf Y₁).prop_of_iso (e.app A).symm (hp A hA)
  exact ⟨RelativelyPerfect.isRelativelyPerfect_of_iso (pullInvPullIso σ K)
      (isRelativelyPerfect_pull_of_isoSquare (pullback.snd f₂ f₁) (pullback.fst f₁ f₂)
        σ.symm (Iso.refl _) (by simp [σ]) h₁),
    RelativelyPerfect.isRelativelyPerfect_of_iso (pullInvPullIso σ K)
      (isRelativelyPerfect_pull_of_isoSquare (pullback.fst f₂ f₁) (pullback.snd f₁ f₂)
        σ.symm (Iso.refl _) (by simp [σ]) h₂)⟩

end DCAG.SingularityCategory
