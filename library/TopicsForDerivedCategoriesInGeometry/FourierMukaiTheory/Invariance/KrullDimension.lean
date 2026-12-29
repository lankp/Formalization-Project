/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.ProperOverField
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.CohenMacaulay.ClosedPoints
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.NonzeroObjects
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Invariance.DepthClosedPoints

/-!
# Krull dimension is a Fourier–Mukai invariant

Proper algebraic spaces over a field that are Fourier–Mukai partners have the same Krull dimension:
it is the largest depth at a closed point, and partners have the same depths at closed points.

## Main results

* `DCAG.Invariance.dimension_eq_of_isEquivalenceOn`: [Lan26k, Corollary 6.5].

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, Corollary 6.5.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.AlgebraicSpace

universe u

namespace DCAG.Invariance

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {k : Type u} [Field k]
  {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} {Y₁ Y₂ : AlgebraicSpaces B S hS}
  {f₁ : Y₁ ⟶ AlgebraicSpace.fieldSpace hS hk σ} {f₂ : Y₂ ⟶ AlgebraicSpace.fieldSpace hS hk σ}

/-- **Corollary 6.5** (`cor:dimension_invariance`): the Krull dimension is a Fourier–Mukai
invariant.

Source statement: "Let $f_i \colon Y_i \to \operatorname{Spec}(k)$ be proper morphisms of algebraic
spaces with $k$ a field. Assume that $Y_1$ and $Y_2$ are Fourier–Mukai partners given by some
$E\in D^b_{\operatorname{coh}}(Y_1\times_k Y_2)$. Then $\dim Y_1=\dim Y_2$." -/
@[paper Lan26k "cor:dimension_invariance"]
theorem dimension_eq_of_isEquivalenceOn (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    {E : D B S hS (pullback f₁ f₂)} (hE : DbCoh _ E)
    (hΦ : IsEquivalenceOn (DbCoh Y₁) (DbCoh Y₂) (transformOver f₁ f₂ E)) :
    dimension B S hS Y₁.1 Y₁.2 = dimension B S hS Y₂.1 Y₂.2 := by
  have hn := nonempty_pts_iff_of_isEquivalenceOn hΦ
  cases isEmpty_or_nonempty (Pts Y₁) with
  | inl h₁ =>
    have h₂ : IsEmpty (Pts Y₂) := not_nonempty_iff.1 fun h ↦ not_nonempty_iff.2 h₁ (hn.2 h)
    exact (iSup_of_empty _).trans (iSup_of_empty _).symm
  | inr h₁ =>
    have h₂ := hn.1 h₁
    obtain ⟨hd₁, hc₁, hl₁⟩ := isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf₁
    obtain ⟨hd₂, hc₂, hl₂⟩ := isDecentSpace_and_isQuasiCompactSpace_and_isLocallyOfFiniteType hf₂
    have h := setOf_localRingDepth_eq_of_isEquivalenceOn hf₁ hf₂ hE hΦ
    refine (isGreatest_localRingDepth_dimension hd₁ hc₁ hl₁).unique ?_
    convert isGreatest_localRingDepth_dimension hd₂ hc₂ hl₂ using 1
    simpa only [Set.image, Set.mem_ofPred_eq, exists_exists_and_eq_and] using
      congrArg (Set.image ((↑) : ℕ∞ → WithBot ℕ∞)) h

end DCAG.Invariance
