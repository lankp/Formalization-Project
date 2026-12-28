/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Hurwitz.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CanonicalDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Hurwitz.Square
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.FieldTrace.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.FieldTrace.Divisor
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.DivisorPushforward
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Birational
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.CharZero

/-!
# The discrepancies of a finite cover

## Main results

* `AlgebraicGeometry.discrepancy_finiteBoundary_add_one`: the discrepancy plus one is multiplied by
  the ramification index.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Proposition 9.18 (2).
-/

public section

open CategoryTheory TopologicalSpace Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V Y Z : Scheme.{u}} [IsIntegral W] [IsNoetherian W] [IsNoetherian V] [IsNoetherian Y]
  [IsNoetherian Z] [IsNormal W] [IsNormal V] [IsNormal Y] [IsNormal Z]
  {g : V ⟶ W} [IsFinite g] {h : Y ⟶ W} [IsProper h] {gY : Z ⟶ Y} [IsFinite gY] {hL : Z ⟶ V}
  [IsProper hL] (hsq : gY ≫ h = hL ≫ g) (hW : IsExcellentOverRat W)
  (hg : IsMaximallyDominating g)
  (hh : IsBirational h) (hhL : IsBirational hL)
  {ω : quasiCoherentDerivedCategory W} (hω : IsDualizingComplex ω.obj)
  (s : RationalSection ω.obj) {s' : RationalSection ((properShriek g).obj ω).obj}
  (hs' : IsFieldTraceSection g hg s s')

include hsq hh hs' hW in
/-- Let `K'` be a divisor on `Z` with the coefficients of the Hurwitz formula for `gY` which is
$\operatorname{div}(h_L^*f)$ plus the canonical divisor of `Z` given by $s'$ and `hL`.  Then `f` has
order zero at every prime divisor of `V`: at the strict transforms the two divisors agree. -/
private theorem orderAt_eq_zero_of_eq_principalCycle_add {K' : AlgebraicCycle Z ℤ}
    (hK : ∀ z : Z, coheight z = 1 → K' z = gY.ramificationIndex z *
      canonicalDivisor h hh hω s (gY z) + (gY.ramificationIndex z - 1))
    {f : V.GenericFunctions}
    (hdiv : K' = principalCycle (hL.genericPullback hhL.isMaximallyDominating f) +
      canonicalDivisor hL hhL (isDualizingComplex_properShriek g ω hω) s')
    {x : V} (hx : coheight x = 1) : V.orderAt f x = 0 := by
  have := isIso_stalkMap_strictTransform hL hhL hx
  have hw : coheight (g x) = 1 := (coheight_apply_of_isFinite g hg x).trans hx
  have h3 := (hK _ (coheight_strictTransform hL hhL hx)).symm.trans
    (DFunLike.congr_fun hdiv (strictTransform hL hhL hx))
  have h4 : canonicalDivisor h hh hω s (gY (strictTransform hL hhL hx)) = s.divisor hω (g x) := by
    rw [eq_strictTransform h hh hw (apply_apply_strictTransform hsq hhL hx),
      canonicalDivisor_strictTransform]
  have h5 := canonicalDivisor_strictTransform hL hhL (isDualizingComplex_properShriek g ω hω)
    s' hx
  have h7 := divisor_apply_of_isFieldTraceSection hω s g hg hW hs' hx
  have h8 := orderAt_genericPullback hL hhL.isMaximallyDominating f (strictTransform hL hhL hx)
  rw [apply_strictTransform] at h8
  change _ = Z.orderAt _ _ + canonicalDivisor hL hhL _ s' _ at h3
  rw [h4, ramificationIndex_strictTransform hsq hg hh hhL hx, h8, h5, h7] at h3
  linarith

include hsq hs' hW hh in
/-- The canonical divisor of `Z` as a scheme proper and birational over `V`, given by the rational
section $s' = \operatorname{Tr}_{L/K} \otimes s$ of $g^!\omega$, satisfies the Hurwitz formula for
`gY` and $K_Y$: it is the canonical divisor of $\operatorname{Tr}_{L/K} \otimes s_Y$. -/
theorem canonicalDivisor_apply_of_isFieldTraceSection {y : Z} (hy : coheight y = 1) :
    canonicalDivisor hL hhL (isDualizingComplex_properShriek g ω hω) s' y =
      gY.ramificationIndex y * canonicalDivisor h hh hω s (gY y) +
        (gY.ramificationIndex y - 1) := by
  obtain ⟨_, -, -, -⟩ :=
    exists_isIntegral_and_bijective_dominantFunctionFieldMap hW.isExcellent h hh
  have hY : IsExcellentOverRat Y := hW.of_locallyOfFiniteType h
  have : CharZero Y.functionField := hY.charZero_stalk _
  have hgY := isMaximallyDominating_of_comp_eq hsq hg hh hhL
  have hωY := isDualizingComplex_properShriek h ω hω
  obtain ⟨s'', hs'', -⟩ := existsUnique_isFieldTraceSection hωY (s.properShriek h hh hω) gY hgY
  have hK {z : Z} (hz : coheight z = 1) :=
    divisor_apply_of_isFieldTraceSection hωY (s.properShriek h hh hω) gY hgY hY hs'' hz
  obtain ⟨e, he, hdiv⟩ := exists_divisor_eq_principalCycle_add hsq hhL hω s'' s'
  obtain ⟨f, rfl⟩ := hL.surjective_genericPullback_of_isBirational hhL e
  have hf (η : genericPoints V) : f η ≠ 0 := fun h0 ↦ by
    obtain ⟨ζ, hζ, hη⟩ := hhL.bijOn.surjOn η.2
    obtain rfl : (⟨hL ζ, hhL.bijOn.mapsTo hζ⟩ : genericPoints V) = η := Subtype.ext hη
    exact he ⟨ζ, hζ⟩ ((congrArg (hL.stalkMap ζ) h0).trans (map_zero (hL.stalkMap ζ).hom))
  have h1 := orderAt_genericPullback_eq_zero hL hhL.isMaximallyDominating hf (fun x ↦ by
    by_cases hx : coheight x = 1
    · exact orderAt_eq_zero_of_eq_principalCycle_add hsq hW hg hh hhL hω s hs' (fun _ ↦ hK) hdiv hx
    · exact orderAt_of_coheight_ne_one _ hx) y
  have h3 := DFunLike.congr_fun hdiv y
  change _ = Z.orderAt _ _ + canonicalDivisor hL hhL _ s' _ at h3
  rw [h1, zero_add] at h3
  exact h3.symm.trans (hK hy)

include hsq in
/-- **Proposition 9.18 (2)** (`prop:vanishing-finite-discrepancy`), the discrepancies of a finite
cover.

Source statement: "Let $h\colon Y \to W$ be a proper birational morphism with $Y$ normal. Consider
the morphisms $g_Y\colon Y_L \to Y$ and $h_L\colon Y_L \to V$ of Lemma 9.17. Let $G^\prime$ be a
prime divisor of $Y_L$ with image $G := g_Y(G^\prime)$ and ramification index $r$ under $g_Y$. Then
$a(G^\prime,V,\Delta_V) + 1 = r(a(G,W,\Delta_W) + 1)$."

The statement is for every commutative square $h \circ g_Y = g \circ h_L$ with `g` and `gY` finite
and `h` and `hL` proper and birational.  The one of Lemma 9.17 is such a square
(`AlgebraicGeometry.isProper_and_isBirational_of_comp_fromNormalizationIn`).  The section `s'` is
$\operatorname{Tr}_{L/K} \otimes s$, and `y` is the generic point of $G'$. -/
@[paper Lan26m "prop:vanishing-finite-discrepancy" "(2)"]
theorem discrepancy_finiteBoundary_add_one {Δ : AlgebraicCycle W ℚ}
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Z} (hy : coheight y = 1) :
    discrepancy hL hhL (isDualizingComplex_properShriek g ω hω) s'
        (isRatCartier_logCanonicalDivisor_finiteBoundary hW g hg hω s hs' hΔ) y + 1 =
      gY.ramificationIndex y * (discrepancy h hh hω s hΔ (gY y) + 1) := by
  have e := logCanonicalDivisor_finiteBoundary hW g hg hω s hs' (Δ := Δ)
  have key (D : AlgebraicCycle V ℚ) (hD : IsRatCartier D)
      (e : D = finitePullback g (logCanonicalDivisor hω s Δ)) :
      ratCartierPullback hL hhL.isMaximallyDominating hD y = gY.ramificationIndex y *
        ratCartierPullback h hh.isMaximallyDominating hΔ (gY y) := by
    subst e
    exact ratCartierPullback_apply_of_comp_eq hsq hg hh hhL hΔ hD y
  rw [discrepancy, discrepancy, key _ _ e,
    canonicalDivisor_apply_of_isFieldTraceSection hsq hW hg hh hhL hω s hs' hy]
  push_cast
  ring

end AlgebraicGeometry
