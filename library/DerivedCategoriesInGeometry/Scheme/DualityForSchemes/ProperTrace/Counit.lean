/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Descent.FlatBaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImage.TorIndependentBaseChange

/-!
# The counit of the adjunction of derived pullback and direct image

For a morphism $h \colon Y \to W$ of Noetherian schemes, the counit $\mathbf{L}h^*\mathbf{R}h_*L \to
L$ is an isomorphism above an open subset of `W` over which `h` is an isomorphism.

## Main results

* `DCAG.Duality.isIso_pullbackQCoh_map_counit`

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tag 08IB.
-/

public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace DCAG.Duality

variable {W Y : Scheme.{u}}

/-- The counit $\mathbf{L}h^*\mathbf{R}h_*L \to L$ is an isomorphism above an open subset over which
`h` is an isomorphism.  By AxiomMath's `DCAG.CategoryTheory.BaseChange.homEquiv_symm_map` its
restriction is the base change map ([Stacks, Tag 08IB]) followed by the counit for the restriction
of `h`. -/
theorem isIso_pullbackQCoh_map_counit [IsNoetherian W] [IsNoetherian Y] (h : Y ⟶ W)
    (W₁ : W.Opens) [IsIso (h ∣_ W₁)] [IsNoetherian W₁.toScheme] [IsNoetherian (h ⁻¹ᵁ W₁).toScheme]
    (L : quasiCoherentDerivedCategory Y) :
    IsIso ((pullbackQCoh (h ⁻¹ᵁ W₁).ι).map ((adjunctionQCoh h).counit.app L)) := by
  have sq := (isPullback_morphismRestrict h W₁).flip
  have h1 := isIso_baseChangeQCoh sq L
  have h2 : (pushforwardQCoh (h ∣_ W₁)).IsEquivalence :=
    (quasiCoherentDerivedPushforwardEquivalenceOfIsIso (h ∣_ W₁)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs _)
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (inv (h ∣_ W₁)))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 _))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 _))).isEquivalence_functor
  have h3 := DCAG.CategoryTheory.BaseChange.homEquiv_symm_map (adjunctionQCoh h)
    (adjunctionQCoh (h ∣_ W₁)) (quasiCoherentDerivedPullbackCompIso (h ∣_ W₁) W₁.ι)
    (quasiCoherentDerivedPullbackCompIso (h ⁻¹ᵁ W₁).ι h ≪≫
      quasiCoherentDerivedPullbackCongr sq.w) L
  have h4 : DCAG.CategoryTheory.BaseChange.map (adjunctionQCoh h)
      (adjunctionQCoh (h ∣_ W₁)) (quasiCoherentDerivedPullbackCompIso (h ∣_ W₁) W₁.ι)
      (quasiCoherentDerivedPullbackCompIso (h ⁻¹ᵁ W₁).ι h ≪≫
      quasiCoherentDerivedPullbackCongr sq.w) L = baseChangeQCoh sq L :=
    congrArg (fun t : TwoSquare _ _ _ _ ↦ NatTrans.app t L)
      (quasiCoherentDerivedBaseChange_eq_twoSquare _ _ _ _ _ _ _ _ sq.w).symm
  rw [h4, Adjunction.homEquiv_counit] at h3
  have h5 : IsIso ((pullbackQCoh (h ∣_ W₁)).map (baseChangeQCoh sq L) ≫
    (adjunctionQCoh (h ∣_ W₁)).counit.app _) := inferInstance
  rw [h3] at h5
  have h6 := @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h5
  exact @IsIso.of_isIso_comp_left _ _ _ _ _ _ _ inferInstance h6

end DCAG.Duality
