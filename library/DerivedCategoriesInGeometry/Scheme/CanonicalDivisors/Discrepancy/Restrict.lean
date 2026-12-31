/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.FlatPreimmersion
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.DualizingOpenImmersion
public import Preliminaries.Tags.Attribute
public import SchemeTheory.MorphismsOfSchemes.Birational.Stability

/-!
# Discrepancies and open subschemes

## Main results

* `AlgebraicGeometry.discrepancy_morphismRestrict`: the discrepancies over an open subscheme of the
  base are those over the base.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (5).

## Tags

discrepancy, open subscheme
-/

public section

open CategoryTheory Order
open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- **Lemma 9.13 (5)** (`lem:vanishing-discrepancies`).

Source statement: "Let $W_1 \subseteq W$ be open and $F$ be a prime divisor of $Y$ meeting
$|h|^{-1}(|W_1|)$. Consider the restriction $Y \times_W W_1 \to W_1$ of $h$. Then the discrepancy of
$F \cap |h|^{-1}(|W_1|)$ with respect to $(W_1,\Delta|_{W_1})$ and this restriction equals $a(F,
W,\Delta)$."

The restriction of `Δ` is the divisor `Δ₁` on $W_1$ with the same coefficients, and the equality
holds at every point of $h^{-1}(W_1)$.  The prime divisor `F` meets $h^{-1}(W_1)$ if and only if its
generic point lies in it. -/
@[paper Lan26m "lem:vanishing-discrepancies" "(5)"]
theorem discrepancy_morphismRestrict (h : Y ⟶ W) [IsProper h] (hh : IsBirational h) (W₁ : W.Opens)
    [IsNoetherian W₁.toScheme] [IsNoetherian (h ⁻¹ᵁ W₁).toScheme] (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) {Δ₁ : AlgebraicCycle W₁.toScheme ℚ} (h₁ : ∀ x, Δ₁ x = Δ (W₁.ι x))
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (y : (h ⁻¹ᵁ W₁).toScheme) :
    discrepancy (h ∣_ W₁) (hh.morphismRestrict W₁)
      (isDualizingComplex_pullbackQCoh_of_isOpenImmersion W₁.ι hω) (s.pullback W₁.ι)
      (isRatCartier_logCanonicalDivisor_pullback W₁.ι hω _ s h₁ hΔ) y =
        discrepancy h hh hω s hΔ ((h ⁻¹ᵁ W₁).ι y) :=
  discrepancy_of_isPullback (isPullback_morphismRestrict h W₁).flip hh (hh.morphismRestrict W₁) hω
    _ s h₁ hΔ y

end AlgebraicGeometry
