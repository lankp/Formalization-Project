/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.DualizingOpenImmersion
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.BaseChange
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Composition

/-!
# Discrepancies and open subschemes

## Main results

* `AlgebraicGeometry.isRatCartier_logCanonicalDivisor_pullback`: the restriction of $K_W + \Delta$
  to an open subscheme is `ℚ`-Cartier.
* `AlgebraicGeometry.discrepancy_morphismRestrict`: the discrepancies over an open subscheme of the
  base are those over the base.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (5).

## Tags

discrepancy, open subscheme
-/

public section

open CategoryTheory Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W W' Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian W'] [IsNormal W']
  [IsNoetherian Y] [IsNormal Y] {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}
  {Δ' : AlgebraicCycle W' ℚ}

/-- The restriction of $K_W + \Delta$ to an open subscheme is its pullback. -/
theorem logCanonicalDivisor_pullback (p : W' ⟶ W) [IsOpenImmersion p]
    (hp : IsMaximallyDominating p) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (h' : ∀ x, Δ' x = Δ (p x))
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    logCanonicalDivisor (isDualizingComplex_pullbackQCoh_of_isOpenImmersion p hω) (s.pullback p)
      Δ' = ratCartierPullback p hp hΔ := by
  ext x
  rw [ratCartierPullback_apply_of_isIso_stalkMap, logCanonicalDivisor_apply,
    logCanonicalDivisor_apply, RationalSection.divisor_pullback_apply p hω, h']

/-- If $K_W + \Delta$ is `ℚ`-Cartier, then so is its restriction to an open subscheme. -/
theorem isRatCartier_logCanonicalDivisor_pullback (p : W' ⟶ W) [IsOpenImmersion p]
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (h' : ∀ x, Δ' x = Δ (p x))
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    IsRatCartier (logCanonicalDivisor (isDualizingComplex_pullbackQCoh_of_isOpenImmersion p hω)
      (s.pullback p) Δ') :=
  logCanonicalDivisor_pullback p (isMaximallyDominating_of_flat p) hω s h' hΔ ▸
    isRatCartier_ratCartierPullback p _ hΔ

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
    discrepancy (h ∣_ W₁) (hh.restrict W₁)
      (isDualizingComplex_pullbackQCoh_of_isOpenImmersion W₁.ι hω) (s.pullback W₁.ι)
      (isRatCartier_logCanonicalDivisor_pullback W₁.ι hω s h₁ hΔ) y =
        discrepancy h hh hω s hΔ ((h ⁻¹ᵁ W₁).ι y) := by
  have hp : IsMaximallyDominating W₁.ι := isMaximallyDominating_of_flat _
  have hq : IsMaximallyDominating (h ⁻¹ᵁ W₁).ι := isMaximallyDominating_of_flat _
  have hr := (hh.restrict W₁).isMaximallyDominating
  have hc : IsMaximallyDominating (h ∣_ W₁ ≫ W₁.ι) := hr.comp hp
  have hd : IsMaximallyDominating ((h ⁻¹ᵁ W₁).ι ≫ h) := hq.comp hh.isMaximallyDominating
  have e₁ : ratCartierPullback (h ∣_ W₁) hr
      (isRatCartier_logCanonicalDivisor_pullback W₁.ι hω s h₁ hΔ) =
        ratCartierPullback (h ∣_ W₁ ≫ W₁.ι) hc hΔ := by
    refine Eq.trans ?_ (ratCartierPullback_comp (h ∣_ W₁) W₁.ι hr hp hc hΔ).symm
    congr 1
    exact logCanonicalDivisor_pullback W₁.ι hp hω s h₁ hΔ
  have e₂ : ratCartierPullback (h ∣_ W₁ ≫ W₁.ι) hc hΔ =
      ratCartierPullback ((h ⁻¹ᵁ W₁).ι ≫ h) hd hΔ := by
    congr 1
    exact morphismRestrict_ι h W₁
  have e₃ := (DFunLike.congr_fun ((e₁.trans e₂).trans
    (ratCartierPullback_comp (h ⁻¹ᵁ W₁).ι h hq hh.isMaximallyDominating hd hΔ)) y).trans
      (ratCartierPullback_apply_of_isIso_stalkMap (h ⁻¹ᵁ W₁).ι _ _ y)
  rw [discrepancy, discrepancy, canonicalDivisor_morphismRestrict h hh hω s W₁ y, e₃]
  rfl

end AlgebraicGeometry
