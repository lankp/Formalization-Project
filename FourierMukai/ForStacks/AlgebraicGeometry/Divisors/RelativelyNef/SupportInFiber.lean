/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.ConnectedFibers
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.SupportInFiber
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Basic

/-!
# Effective divisors with support in a fibre and nef negative

Let $\pi \colon W \to X$ be a proper birational morphism of normal schemes and let `E` be a nonzero
effective `ℚ`-Cartier divisor on `W` with support in the fibre over a point `x`.  If $-E$ is
$\pi$-nef, then the support of `E` is the whole fibre.

## Main results

* `AlgebraicGeometry.closedSupport_eq_preimage_of_isRelativelyNef_neg`: the statement above.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.14.

## Tags

nef divisor, exceptional divisor, fibre, birational morphism
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- **Lemma 10.14** (`lem:klt-models-fiber`): let $\pi \colon W \to X$ be a proper birational
morphism of normal schemes with `X` integral and Noetherian, and let `E` be a nonzero effective
`ℚ`-Cartier divisor on `W` with support in the fibre of `x`.  If $-E$ is $\pi$-nef, then the support
of `E` is the fibre of `x`.

Source statement: "Assume \Cref{setup:standing}. Let $\pi\colon W \to X$ be a projective birational
morphism with $W$ normal. Consider a nonzero effective $\mathbb{Q}$-Cartier $\mathbb{Q}$-divisor $E$
on $W$ with $\operatorname{Supp}(E) \subseteq |\pi|^{-1}(x)$. If $-E$ is $\pi$-nef, then
$\operatorname{Supp}(E) = |\pi|^{-1}(x)$."

In Setup 10.1 (`setup:standing`) `X` is the spectrum of a complete normal Noetherian local ring
which contains `ℚ`, has rational singularities and has dimension at least two, and `x` is its closed
point.  Of this it is used that `X` is normal, integral and Noetherian; `x` can be any point, and it
follows that `x` is closed, because the support of `E` is closed and not empty and $\pi$ is proper.
A projective morphism is proper, and this is what is used of $\pi$. -/
@[paper Lan26m "lem:klt-models-fiber"]
theorem closedSupport_eq_preimage_of_isRelativelyNef_neg {W X : Scheme.{u}} [IsNormal X]
    [IsIntegral X] [IsNoetherian X] [IsNormal W] [IsLocallyNoetherian W] (π : W ⟶ X) [IsProper π]
    (hπ : IsBirational π) {x : X} {E : AlgebraicCycle W ℚ} (hE : 0 ≤ E)
    (hE0 : E ≠ 0) (hC : IsRatCartier E) (hsupp : (E.closedSupport : Set W) ⊆ π ⁻¹' {x})
    (hnef : IsRelativelyNef π (-E)) : (E.closedSupport : Set W) = π ⁻¹' {x} := by
  obtain ⟨r, D, hr, hDE, hl⟩ := isRatCartier_iff_exists_isLocallyPrincipal.1 hC
  have hr0 : (0 : ℚ) < r := by exact_mod_cast hr
  have hDw (w : W) : (D w : ℚ) = r * E w := by simpa using DFunLike.congr_fun hDE w
  have hs : (D.toRat.closedSupport : Set W) = E.closedSupport := by
    ext w
    simp [AlgebraicCycle.mem_closedSupport_iff, hDw, hr0.ne']
  have := hl.isInvertible_divisorSheaf
  have := hl.neg.isInvertible_divisorSheaf
  by_contra hne
  obtain ⟨C, i, _, _, hdim, hpos⟩ := exists_curve_fiber_of_closedSupport_ne π hπ (D := D)
    (fun w ↦ by exact_mod_cast (hDw w).symm ▸ mul_nonneg hr0.le (hE w))
    (fun h ↦ hE0 (DFunLike.ext _ _ fun w ↦ by simpa [h, hr0.ne'] using (hDw w).symm)) hl
    (hs ▸ hsupp) (hs ▸ hne)
  have h := (isRelativelyNef_iff π hr (E := -D) (by ext w; simp [hDw]) hl.neg).1 hnef x C i ‹_› ‹_›
    hdim
  rw [relativeCurveDegree, invertibleCurveDegree_divisorSheaf_neg _ _ _ _ hl, le_div_iff₀ hr0,
    zero_mul] at h
  exact (neg_nonneg.1 (Int.cast_nonneg_iff.1 h)).not_gt hpos

end AlgebraicGeometry
