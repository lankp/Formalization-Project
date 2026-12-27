/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.GenericFunctions.Pullback

/-!
# Pullbacks of `ℚ`-Cartier divisors along composites

## Main results

* `AlgebraicGeometry.ratCartierPullback_comp`: $(h \circ g)^*D = g^*h^*D$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Definition 9.2 and the
  proof of Lemma 9.13 (1).
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

variable {W Y Z : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  [IsNoetherian Z] [IsNormal Z]

/-- $(h \circ g)^*D = g^*h^*D$ for a `ℚ`-Cartier divisor `D`. -/
theorem ratCartierPullback_comp (g : Z ⟶ Y) (h : Y ⟶ W)
    (hg : IsMaximallyDominating g) (hh : IsMaximallyDominating h)
    (hgh : IsMaximallyDominating (g ≫ h))
    {D : AlgebraicCycle W ℚ} (hD : IsRatCartier D) :
    ratCartierPullback (g ≫ h) hgh hD =
      ratCartierPullback g hg (isRatCartier_ratCartierPullback h hh hD) := by
  ext z
  obtain ⟨n, hn, hloc⟩ := id hD
  obtain ⟨U, ψ, hU, hψ⟩ := hloc (h (g z))
  have h1 := (isLocalEquation_ratCartierPullback (g ≫ h) hgh hD hψ).mul_apply_eq z hU
  have h2 := (isLocalEquation_ratCartierPullback g hg (isRatCartier_ratCartierPullback h hh hD)
    (isLocalEquation_ratCartierPullback h hh hD hψ)).mul_apply_eq z hU
  rw [Scheme.Hom.genericPullback_comp g h hg hh, ← h2] at h1
  exact mul_left_cancel₀ (by exact_mod_cast hn.ne') h1

end AlgebraicGeometry
