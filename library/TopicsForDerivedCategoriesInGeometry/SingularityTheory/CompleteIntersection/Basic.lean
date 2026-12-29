/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.SingularityTheory.CompleteIntersection.Defs

/-!
# Characterizing lemma for Fourier–Mukai partners

Lemmas on the definitions of
`library/TopicsForDerivedCategoriesInGeometry/SingularityTheory/CompleteIntersection/Defs.lean`: the
condition that
defines Fourier–Mukai partners over a base.
-/

@[expose] public section

open CategoryTheory

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.CompleteIntersection

open _root_.AlgebraicGeometry

/-- `f₁` and `f₂` are Fourier–Mukai partners if and only if there is a kernel in
$D^b_{\mathrm{coh}}(Y_1 \times_S Y_2)$ whose transform restricts to an equivalence. -/
theorem areFourierMukaiPartners_iff {S Y₁ Y₂ : Scheme.{u}} {f₁ : Y₁ ⟶ S} {f₂ : Y₂ ⟶ S} :
    AreFourierMukaiPartners f₁ f₂ ↔
      ∃ E : DerivedCategory (Limits.pullback f₁ f₂).Modules, boundedCoherentDerived _ E ∧
        ∃ h : ∀ M : BoundedCoherentDerived Y₁,
          boundedCoherentDerived Y₂ ((fourierMukai f₁ f₂ E).obj M.obj),
          (fourierMukaiOn f₁ f₂ E (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
            h).IsEquivalence :=
  .rfl

end DCAG.CompleteIntersection
