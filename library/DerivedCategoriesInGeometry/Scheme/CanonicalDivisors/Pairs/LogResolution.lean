/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CrepantDivisor.Defs
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Restrict
public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Defs
public import SchemeTheory.MorphismsOfSchemes.Birational.LogResolution.Defs
import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.EtaleFpqcLocalAtTarget
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CrepantDivisor.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CrepantDivisor.LogResolution
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.StrictNormalCrossings
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Basic
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Crepant
import SchemeTheory.Divisors.StrictNormalCrossings.RegularPullback
import SchemeTheory.EtaleCohomology.Morphisms.Etale.Facts
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Basic
import SchemeTheory.MorphismsOfSchemes.Projective.QuasiProjectiveOverAmpleBase
import SchemeTheory.MorphismsOfSchemes.Properties.ExcellentCriteria

/-!
# Klt pairs and log resolutions

A pair $(W, \Delta)$ is klt if and only if the coefficients of $\Delta$ are less than one and the
discrepancies of the exceptional prime divisors of one log resolution are greater than $-1$.

## Main results

* `AlgebraicGeometry.isKltPair_of_isRegular`: the criterion with a proper birational morphism from a
  regular scheme.
* `AlgebraicGeometry.IsLogResolution.isKltPair_iff`: the criterion with one log resolution.
* `AlgebraicGeometry.IsLogResolution.isKltPair_morphismRestrict`: the restriction to an open subset,
  if there is a log resolution.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (3).

## Tags

klt pair, log resolution, discrepancy
-/

public section

open CategoryTheory Order TopologicalSpace
open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory W} {Δ : AlgebraicCycle W ℚ}

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies`), the claim in parentheses with the first
claim.

Source statement: "Assume that $\Delta$ is effective.  Set $B := h^\ast(K_W+\Delta) - K_Y$. Suppose
that $a(G, Y,B) > -1$ for every prime divisor $G$ of every normal scheme proper and birational over
$Y$ (e.g. if $Y$ is regular and $B$ has strict normal crossings support and all coefficients $< 1$).
Then $(W,\Delta)$ is klt." -/
@[paper Lan26m "lem:vanishing-discrepancies" "(3, regular)"]
theorem isKltPair_of_isRegular (hW : IsExcellentScheme W) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hY : IsRegular Y)
    (hsnc : HasStrictNormalCrossingsSupport (crepantDivisor h hh hω s hΔ).closedSupport)
    (h1 : ∀ y, crepantDivisor h hh hω s hΔ y < 1) : IsKltPair Δ :=
  isKltPair_of_forall_neg_one_lt_discrepancy hW hω s hw h0 hΔ h hh fun _ _ _ g _ hg _ hz ↦
    neg_one_lt_discrepancy_of_isRegular hY
      ((isQuasiExcellentScheme_and_isExcellentScheme_of_locallyOfFiniteType h).2 hW)
      (isWeilDivisor_crepantDivisor h hh hω s hΔ) hsnc h1 g hg _ _ _ hz

/-- The coefficients of `B` are less than one if those of $\Delta$ are and the discrepancies of the
exceptional prime divisors are greater than $-1$. -/
private theorem crepantDivisor_lt_one (h : Y ⟶ W) [IsProper h] (hh : IsBirational h)
    (hω : IsDualizingComplex ω.obj) (s : RationalSection ω.obj)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) (h1 : ∀ w, Δ w < 1)
    (h2 : ∀ y, h.IsExceptionalPoint y → -1 < discrepancy h hh hω s hΔ y) (y : Y) :
    crepantDivisor h hh hω s hΔ y < 1 := by
  by_cases hU : h y ∈ h.isoOpen
  · rw [crepantDivisor_apply, discrepancy_of_mem_isoOpen h hh hω s hΔ hU, neg_neg]
    exact h1 _
  · by_cases hy : coheight y = 1
    · rw [crepantDivisor_apply]
      exact neg_lt.1 (h2 y ⟨hy, hU⟩)
    · have h' : crepantDivisor h hh hω s hΔ y = 0 := not_not.1 fun h0 ↦
        hy (isWeilDivisor_crepantDivisor h hh hω s hΔ h0)
      exact h' ▸ one_pos

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies`), one log resolution.

Source statement: "In particular, $(W,\Delta)$ is klt if, and only if, the following holds for one
log resolution $h$ of $(W,\Delta)$: all coefficients of $\Delta$ are $< 1$, and
$a(F, W,\Delta) > -1$ for every $h$-exceptional $F$."

Here `h` is any log resolution; there is one by Lemma 9.14. -/
@[paper Lan26m "lem:vanishing-discrepancies" "(3, one log resolution)"]
theorem IsLogResolution.isKltPair_iff (hW : IsExcellentScheme W) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) (hw : Δ.IsWeilDivisor) (h0 : 0 ≤ Δ)
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {h : Y ⟶ W} [IsProper h]
    (hh : IsLogResolution h Δ) : IsKltPair Δ ↔ (∀ w, Δ w < 1) ∧
      ∀ y, h.IsExceptionalPoint y → -1 < discrepancy h hh.isBirational hω s hΔ y := by
  refine ⟨fun H ↦ ?_, fun ⟨h1, h2⟩ ↦ isKltPair_of_isRegular hW hω s hw h0 hΔ h hh.isBirational
    hh.isRegular (hh.hasStrictNormalCrossingsSupport_crepantDivisor hw hω s hΔ)
      (crepantDivisor_lt_one h hh.isBirational hω s hΔ h1 h2)⟩
  obtain ⟨-, -, _, H⟩ := (AlgebraicGeometry.isKltPair_iff hω s).1 H
  refine ⟨fun w ↦ ?_, fun y hy ↦ H Y h hh.isBirational y hy.1⟩
  by_cases h' : Δ w = 0
  · exact h' ▸ one_pos
  · have := H Y h hh.isBirational _ (coheight_strictTransform h hh.isBirational (hw h'))
    rw [discrepancy_strictTransform h hh.isBirational hω s _ (hw h')] at this
    exact neg_lt_neg_iff.1 this

omit [IsNoetherian W] [IsNormal W] [IsNormal Y] in
/-- The preimage of a Noetherian open subscheme is Noetherian. -/
private lemma isNoetherian_preimage (h : Y ⟶ W) [QuasiCompact h] (U : W.Opens)
    [IsNoetherian U.toScheme] : IsNoetherian (h ⁻¹ᵁ U).toScheme :=
  { isLocallyNoetherian_of_isOpenImmersion (h ⁻¹ᵁ U).ι with
    toCompactSpace := QuasiCompact.compactSpace_of_compactSpace (h ∣_ U) }

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies`), a step of the proof of the last claim: if
$(W, \Delta)$ is klt and has a log resolution, then $(U, \Delta|_U)$ is klt for every open subset
`U` of `W`.

Source statement: "Then $B$ has strict normal crossings support and all coefficients $< 1$. The same
holds for $B|_{Y \times_W U}$.  By [Lemma 9.10 (2)], this restriction is the divisor $B$ for
$(U,\Delta|_U)$ and the restriction $Y \times_W U \to U$ of $h$."

By Lemma 9.14 every pair has a log resolution, which then gives the last claim.  The restriction of
$\Delta$ is the divisor `Δ₁` on `U` with the same coefficients. -/
theorem IsLogResolution.isKltPair_morphismRestrict (hW : IsExcellentScheme W) (H : IsKltPair Δ)
    {h : Y ⟶ W} (hh : IsLogResolution h Δ) (U : W.Opens) [IsNoetherian U.toScheme]
    {Δ₁ : AlgebraicCycle U.toScheme ℚ} (h₁ : ∀ x, Δ₁ x = Δ (U.ι x)) : IsKltPair Δ₁ := by
  have : IsProper h := (IsProjective.isQuasiProjective_and_isProper hh.isProjective).2
  obtain ⟨ω, hω, s, hΔ, -⟩ := H.exists_neg_one_lt_discrepancy
  have hb := hh.isBirational
  have h2 := (hh.isKltPair_iff hW hω s H.isWeilDivisor H.nonneg hΔ).1 H
  have : IsNoetherian (h ⁻¹ᵁ U).toScheme := isNoetherian_preimage h U
  have hω' := isDualizingComplex_pullbackQCoh_of_isOpenImmersion U.ι hω
  have hΔ₁ := isRatCartier_logCanonicalDivisor_pullback U.ι hω hω' s h₁ hΔ
  have hB (y) : crepantDivisor (h ∣_ U) (hb.morphismRestrict U) hω' (s.pullback U.ι) hΔ₁ y =
      crepantDivisor h hb hω s hΔ ((h ⁻¹ᵁ U).ι y) := by
    rw [crepantDivisor_apply, crepantDivisor_apply,
      discrepancy_morphismRestrict h hb U hω s h₁ hΔ y]
  refine isKltPair_of_isRegular (hW.restrict U) hω' (s.pullback U.ι) (fun x hx ↦ ?_) (fun x ↦ ?_)
    hΔ₁ (h ∣_ U) (hb.morphismRestrict U) ?_ ?_ fun y ↦ ?_
  · rw [Function.mem_support, h₁] at hx
    exact (coheight_apply_of_isIso_stalkMap U.ι x).symm.trans (H.isWeilDivisor hx)
  · rw [h₁]
    exact H.nonneg _
  · exact isRegular_of_etale (h ⁻¹ᵁ U).ι hh.isRegular
  · have e : (crepantDivisor (h ∣_ U) (hb.morphismRestrict U) hω' (s.pullback U.ι)
        hΔ₁).closedSupport =
        (crepantDivisor h hb hω s hΔ).closedSupport.preimage (h ⁻¹ᵁ U).ι.continuous := by
      refine Closeds.ext (.trans (congrArg closure ?_)
        ((h ⁻¹ᵁ U).ι.isOpenEmbedding.isOpenMap.preimage_closure_eq_closure_preimage
          (h ⁻¹ᵁ U).ι.continuous _).symm)
      ext y
      exact not_congr (Eq.congr_left (hB y))
    exact e ▸ (hh.hasStrictNormalCrossingsSupport_crepantDivisor H.isWeilDivisor hω s
      hΔ).preimage_of_smooth _
  · rw [hB]
    exact crepantDivisor_lt_one h hb hω s hΔ h2.1 h2.2 _

end AlgebraicGeometry
