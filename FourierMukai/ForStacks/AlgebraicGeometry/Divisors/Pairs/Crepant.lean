/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CrepantDivisor.Basic
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
public import FourierMukai.Tags.Attribute
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.LocalRing
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.Domination

/-!
# Klt pairs and crepant models

## Main results

* `AlgebraicGeometry.isKltPair_of_forall_neg_one_lt_discrepancy`: a pair $(W, \Delta)$ is klt if the
  discrepancies with respect to $(Y, B)$ are greater than $-1$, where
  $K_Y + B = h^*(K_W + \Delta)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (3).

## Tags

klt pair, discrepancy, crepant
-/

public section

open CategoryTheory Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies`), the first claim.

Source statement: "Assume that $\Delta$ is effective.  Set $B := h^\ast(K_W+\Delta) - K_Y$. Suppose
that $a(G, Y,B) > -1$ for every prime divisor $G$ of every normal scheme proper and birational over
$Y$ […]. Then $(W,\Delta)$ is klt."

The discrepancies with respect to $(Y, B)$ are taken for the dualizing complex $h^!\omega$ and its
rational section defined by `s`; by `AlgebraicGeometry.discrepancy_eq` they do not depend on this
choice. -/
@[paper Lan26m "lem:vanishing-discrepancies" "(3, first claim)"]
theorem isKltPair_of_forall_neg_one_lt_discrepancy (hW : IsExcellentScheme W)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (h : Y ⟶ W) [IsProper h]
    (hh : IsBirational h)
    (hB : ∀ (Z : Scheme.{u}) [IsNoetherian Z] [IsNormal Z] (g : Z ⟶ Y) [IsProper g]
      (hg : IsBirational g) (z : Z), coheight z = 1 → -1 < discrepancy g hg
        (isDualizingComplex_properShriek h ω hω) (s.properShriek h hh hω)
        (isRatCartier_logCanonicalDivisor_crepantDivisor h hh hω s hΔ) z) :
    IsKltPair Δ := by
  refine (isKltPair_iff hω s).2 ⟨hw, h0, hΔ, fun Y' _ _ h' _ hh' y hy ↦ ?_⟩
  obtain ⟨Z, _, _, g, g', _, _, hg, hg', e⟩ := exists_isNormal_isBirational_comp_eq hW h h' hh hh'
  have h1 : discrepancy (g' ≫ h') (hg'.comp hh') hω s hΔ (strictTransform g' hg' hy) =
      discrepancy (g ≫ h) (hg.comp hh) hω s hΔ (strictTransform g' hg' hy) := by
    congr 1
    exact e.symm
  rw [← discrepancy_comp_strictTransform g' h' hg' hh' hω s hΔ hy, h1,
    discrepancy_comp h hh hω s hΔ g hg]
  exact hB Z g hg _ (coheight_strictTransform g' hg' hy)

end AlgebraicGeometry
