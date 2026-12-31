/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Defs
public import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CanonicalDivisor.LocalComparison
import SchemeTheory.Divisors.RatCartier.Additive
import SchemeTheory.Divisors.RatCartier.Basic
import SchemeTheory.MorphismsOfSchemes.MaximallyDominating

/-!
# Discrepancies do not depend on the canonical divisor

## Main results

* `AlgebraicGeometry.discrepancy_strictTransform`: the discrepancy of a strict transform.
* `AlgebraicGeometry.discrepancy_eq_sub_ratCartierPullback`: the dependence on $\Delta$.
* `AlgebraicGeometry.isRatCartier_logCanonicalDivisor`: that $K_W + \Delta$ is `ℚ`-Cartier does not
  depend on the choice of the dualizing complex and the rational section.
* `AlgebraicGeometry.discrepancy_eq`: neither do the discrepancies.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.9 (4),
  Lemma 9.10 (3).
-/

public section

open CategoryTheory Order
open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] {ω ω' : quasiCoherentDerivedCategory W}

/-- The coefficient of $K_W + \Delta$ at a point is the sum of those of $K_W$ and $\Delta$. -/
theorem logCanonicalDivisor_apply (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (Δ : AlgebraicCycle W ℚ) (w : W) : logCanonicalDivisor hω s Δ w = s.divisor hω w + Δ w := rfl

/-- The discrepancy at a point `y` above the open subset $U_h$ over which `h` is an isomorphism is
the negative of the coefficient of `Δ` at the image of `y`. -/
theorem discrepancy_of_mem_isoOpen [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    {Δ : AlgebraicCycle W ℚ} (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y}
    (hy : h y ∈ h.isoOpen) :
    discrepancy h hh hω s hΔ y = -Δ (h y) := by
  have := isIso_stalkMap_of_isIso_restrict h h.isoOpen hy
  rw [discrepancy, canonicalDivisor_apply h hh hω s hy, ratCartierPullback_apply_of_isIso_stalkMap,
    logCanonicalDivisor_apply]
  ring

/-- $a(F, W, \Delta) = a(F, W, 0) - \operatorname{coeff}_F(h^*\Delta)$ if $K_W$ and $\Delta$ are
`ℚ`-Cartier. -/
theorem discrepancy_eq_sub_ratCartierPullback [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W)
    [IsProper h] (hh : IsBirational h) {Δ : AlgebraicCycle W ℚ}
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (h0 : IsRatCartier (logCanonicalDivisor hω s 0)) (hΔ : IsRatCartier Δ)
    (hs : IsRatCartier (logCanonicalDivisor hω s Δ)) (y : Y) :
    discrepancy h hh hω s hs y =
      discrepancy h hh hω s h0 y - ratCartierPullback h hh.isMaximallyDominating hΔ y := by
  have e : logCanonicalDivisor hω s Δ = logCanonicalDivisor hω s 0 + Δ := by
    rw [logCanonicalDivisor, logCanonicalDivisor, add_zero]
  have h1 : ratCartierPullback h hh.isMaximallyDominating hs =
      ratCartierPullback h hh.isMaximallyDominating h0 +
        ratCartierPullback h hh.isMaximallyDominating hΔ := by
    rw [← ratCartierPullback_add h hh.isMaximallyDominating h0 hΔ (e ▸ hs)]
    congr 1
  rw [discrepancy, discrepancy, h1, sub_sub, Function.locallyFinsuppWithin.coe_add, Pi.add_apply]

/-- **Definition 9.9 (4)** (`def:pairs`), the strict transforms.

Source statement: "For a strict transform, set $a(h^{-1}_\ast P, W,\Delta) :=
-\operatorname{coeff}_P(\Delta)$."

Here it is a property of the coefficient of $K_Y - h^*(K_W + \Delta)$. -/
@[paper Lan26m "def:pairs" "(4, strict transforms)"]
theorem discrepancy_strictTransform [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    {Δ : AlgebraicCycle W ℚ} (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {w : W}
    (hw : coheight w = 1) : discrepancy h hh hω s hΔ (strictTransform h hh hw) = -Δ w := by
  rw [discrepancy_of_mem_isoOpen h hh hω s hΔ (apply_strictTransform_mem_isoOpen h hh hw),
    apply_strictTransform]

/-- If the canonical divisors of `s'` and `s` differ by $\operatorname{div}(f)$ on `V` and
$n(K_W + \Delta) = \operatorname{div}(\psi)$ on `U` for the canonical divisor of `s`, then
$n(K_W + \Delta) = \operatorname{div}(\psi f^n)$ on $U \cap V$ for the one of `s'`. -/
theorem isLocalEquation_logCanonicalDivisor (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) {s : RationalSection ω.obj} {s' : RationalSection ω'.obj}
    {Δ : AlgebraicCycle W ℚ} {V : W.Opens} {f : W.GenericFunctions}
    (hf : ∀ η, f η ≠ 0)
    (e : ∀ w ∈ V, s'.divisor hω' w = W.orderAt f w + s.divisor hω w) {n : ℕ}
    {U : W.Opens} {ψ : W.GenericFunctions}
    (hψ : IsLocalEquation (logCanonicalDivisor hω s Δ) n U ψ) :
    IsLocalEquation (logCanonicalDivisor hω' s' Δ) n (U ⊓ V) (ψ * f ^ n) := by
  have h1 := hψ.add (D' := (principalCycle f).toRat) (m := 1) (V := ⊤) (φ := f)
    ⟨hf, fun x _ ↦ by simp⟩
  rw [pow_one, mul_one] at h1
  refine ⟨h1.ne_zero, fun w hw ↦
    (congrArg ((n : ℚ) * ·) ?_).trans (h1.mul_apply_eq w ⟨hw.1, trivial⟩)⟩
  have h2 : (s'.divisor hω' w : ℚ) = W.orderAt f w + s.divisor hω w := by exact_mod_cast e w hw.2
  have h3 : (logCanonicalDivisor hω s Δ + (principalCycle f).toRat) w =
      logCanonicalDivisor hω s Δ w + W.orderAt f w := rfl
  rw [h3, logCanonicalDivisor_apply, logCanonicalDivisor_apply, h2]
  ring

/-- **Lemma 9.10 (3)** (`lem:vanishing-same-section`), the property to be `ℚ`-Cartier.

Source statement: "Let $\Delta$ be a $\mathbb{Q}$-divisor on $W$, not necessarily effective, such
that $K_W+\Delta$ is $\mathbb{Q}$-Cartier.  Then $K_W + \Delta$ is $\mathbb{Q}$-Cartier for every
choice of $\omega^\bullet_W$ and $s$." -/
@[paper Lan26m "lem:vanishing-same-section" "(3, ℚ-Cartier)"]
theorem isRatCartier_logCanonicalDivisor (hω : IsDualizingComplex ω.obj)
    (hω' : IsDualizingComplex ω'.obj) (s : RationalSection ω.obj) (s' : RationalSection ω'.obj)
    {Δ : AlgebraicCycle W ℚ} (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    IsRatCartier (logCanonicalDivisor hω' s' Δ) := by
  obtain ⟨n, hn, hloc⟩ := hΔ
  refine ⟨n, hn, fun x ↦ ?_⟩
  obtain ⟨U, ψ, hU, hψ⟩ := hloc x
  obtain ⟨V, f, hV, hf, e, -⟩ := exists_mem_divisor_eq_orderAt_add hω hω' s s' x
  exact ⟨U ⊓ V, _, ⟨hU, hV⟩, isLocalEquation_logCanonicalDivisor hω hω' hf e hψ⟩

/-- **Lemma 9.10 (3)** (`lem:vanishing-same-section`), the discrepancies.

Source statement: "Moreover, $K_Y - h^\ast(K_W+\Delta)$ does not depend on this choice.  Hence,
neither do the discrepancies $a(F,W,\Delta)$."

The equation at every point `y` of `Y` says that the divisors $K_Y - h^*(K_W + \Delta)$ are equal.
-/
@[paper Lan26m "lem:vanishing-same-section" "(3, discrepancies)"]
theorem discrepancy_eq [IsNoetherian Y] [IsNormal Y] (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h) (hω : IsDualizingComplex ω.obj) (hω' : IsDualizingComplex ω'.obj)
    (s : RationalSection ω.obj) (s' : RationalSection ω'.obj) {Δ : AlgebraicCycle W ℚ}
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ))
    (hΔ' : IsRatCartier (logCanonicalDivisor hω' s' Δ)) (y : Y) :
    discrepancy h hh hω s hΔ y = discrepancy h hh hω' s' hΔ' y := by
  obtain ⟨n, hn, hloc⟩ := id hΔ
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (h y)
  obtain ⟨V, f, hV, hf, e, eY⟩ := exists_mem_divisor_eq_orderAt_add hω hω' s s' (h y)
  have h1 := isLocalEquation_logCanonicalDivisor hω hω' hf e hψ
  have hm := hh.isMaximallyDominating
  have h2 := (isLocalEquation_ratCartierPullback h hm hΔ' h1).mul_apply_eq y ⟨hU, hV⟩
  have h3 := (isLocalEquation_ratCartierPullback h hm hΔ hψ).mul_apply_eq y hU
  have hf' := h.genericPullback_ne_zero hm hf
  have hfn : ∀ η, (h.genericPullback hm f ^ n) η ≠ 0 :=
    isUnit_iff_forall_ne_zero.1 ((isUnit_iff_forall_ne_zero.2 hf').pow n)
  rw [map_mul, map_pow, orderAt_mul (h.genericPullback_ne_zero hm hψ.ne_zero _)
    (hfn _), orderAt_pow (hf' _)] at h2
  push_cast at h2
  have h4 : ratCartierPullback h hm hΔ' y = ratCartierPullback h hm hΔ y +
      Y.orderAt (h.genericPullback hm f) y :=
    mul_left_cancel₀ (by exact_mod_cast hn.ne' : (n : ℚ) ≠ 0) (by rw [h2, ← h3]; ring)
  rw [discrepancy, discrepancy, h4, eY Y h hh y hV]
  push_cast
  ring

end AlgebraicGeometry
