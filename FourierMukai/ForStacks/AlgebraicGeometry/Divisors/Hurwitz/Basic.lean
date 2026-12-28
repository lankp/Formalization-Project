/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Hurwitz.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.FieldTrace.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Dualizing
public import FourierMukai.Tags.Attribute
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.FieldTrace.Divisor

/-!
# The canonical divisor and the boundary of a finite cover

## Main results

* `AlgebraicGeometry.toRat_divisor_eq_finitePullback_add`:
  $K_V = g^*K_W + \sum_{P'}(r_{P'} - 1)P'$.
* `AlgebraicGeometry.logCanonicalDivisor_finiteBoundary`: $K_V + \Delta_V = g^*(K_W + \Delta_W)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.16 (3)
  and Proposition 9.18 (1).
-/

public section

open CategoryTheory TopologicalSpace Order
open Stacks.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W V : Scheme.{u}} [IsIntegral W] [IsNormal W] [IsNoetherian W] [IsNoetherian V]
  [IsNormal V] {ω : quasiCoherentDerivedCategory W}

variable (hW : IsExcellentOverRat W) (g : V ⟶ W) [IsFinite g]
  (hg : IsMaximallyDominating g) (hω : IsDualizingComplex ω.obj)

/-- The coefficient of the ramification divisor at a prime divisor. -/
theorem ramificationDivisor_apply {x : V} (hx : coheight x = 1) :
    ramificationDivisor hW g hg ⟨ω, hω⟩ x = g.ramificationIndex x - 1 := ite_eq_left hx

/-- The ramification divisor is zero outside the points of codimension one. -/
theorem isWeilDivisor_ramificationDivisor :
    (ramificationDivisor hW g hg ⟨ω, hω⟩).IsWeilDivisor := fun x hx ↦ by
  by_contra h
  exact hx (ite_eq_right h)

/-- The coefficient of $\Delta_V$ at a prime divisor. -/
theorem finiteBoundary_apply (Δ : AlgebraicCycle W ℚ) {x : V} (hx : coheight x = 1) :
    finiteBoundary hW g hg ⟨ω, hω⟩ Δ x =
      g.ramificationIndex x * Δ (g x) - (g.ramificationIndex x - 1) := by
  change _ - ((ramificationDivisor hW g hg ⟨ω, hω⟩ x : ℤ) : ℚ) = _
  rw [ramificationDivisor_apply hW g hg hω hx]
  push_cast
  rfl

/-- If `Δ` is a Weil divisor, then so is $\Delta_V$. -/
theorem isWeilDivisor_finiteBoundary {Δ : AlgebraicCycle W ℚ} (hΔ : Δ.IsWeilDivisor) :
    (finiteBoundary hW g hg ⟨ω, hω⟩ Δ).IsWeilDivisor := fun x hx ↦ by
  by_contra h
  have h1 := not_not.1 fun h' ↦ h (isWeilDivisor_finitePullback g hg hΔ h')
  have h2 := not_not.1 fun h' ↦ h (isWeilDivisor_ramificationDivisor hW g hg hω h')
  refine hx ?_
  change _ - ((ramificationDivisor hW g hg ⟨ω, hω⟩ x : ℤ) : ℚ) = 0
  rw [h1, h2]
  simp

variable (s : RationalSection ω.obj) {s' : RationalSection ((properShriek g).obj ω).obj}
  (hs' : IsFieldTraceSection g hg s s') {Δ : AlgebraicCycle W ℚ}

include hs' in
/-- **Lemma 9.16 (3)** (`lem:vanishing-hurwitz`), the canonical divisor.

Source statement: "Finally, the canonical divisor $K_V$ associated with $g^!\omega^\bullet_W$ and
the components of $\operatorname{Tr}_{L/K} \otimes s$ satisfies
$K_V = g^\ast K_W + \sum_{P^\prime}(r_{P^\prime} - 1)P^\prime$, where the sum runs over all prime
divisors of $V$."

Here `g` is any maximally dominating finite morphism of normal Noetherian schemes, as the
normalization in `L` is, and `s'` is $\operatorname{Tr}_{L/K} \otimes s$.  The duality for `g` is
used on the sections over affine open subsets, which are then localized. -/
@[paper Lan26m "lem:vanishing-hurwitz" "(3, the canonical divisor)"]
theorem toRat_divisor_eq_finitePullback_add :
    (s'.divisor (isDualizingComplex_properShriek g ω hω)).toRat =
      finitePullback g (s.divisor hω).toRat + (ramificationDivisor hW g hg ⟨ω, hω⟩).toRat := by
  ext x
  change ((_ : ℤ) : ℚ) = g.ramificationIndex x * ((_ : ℤ) : ℚ) + ((_ : ℤ) : ℚ)
  by_cases hx : coheight x = 1
  · rw [divisor_apply_of_isFieldTraceSection hω s g hg hW hs' hx,
      ramificationDivisor_apply hW g hg hω hx]
    push_cast
    rfl
  · have h1 := not_not.1 fun h ↦ hx (s'.isWeilDivisor_divisor
      (isDualizingComplex_properShriek g ω hω) h)
    have h2 := not_not.1 fun h ↦ hx (isWeilDivisor_ramificationDivisor hW g hg hω h)
    have h3 := not_not.1 fun h ↦ hx ((coheight_apply_of_isFinite g hg x).symm.trans
      (s.isWeilDivisor_divisor hω h))
    rw [h1, h2, h3]
    simp

include hs' in
/-- **Proposition 9.18 (1)** (`prop:vanishing-finite-discrepancy`), the pullback.

Source statement: "The $\mathbb{Q}$-divisor $K_V + \Delta_V$ equals $g^\ast(K_W + \Delta_W)$, and it
is $\mathbb{Q}$-Cartier."

This is the first claim; it holds for every `ℚ`-divisor on `W`. -/
@[paper Lan26m "prop:vanishing-finite-discrepancy" "(1, the pullback)"]
theorem logCanonicalDivisor_finiteBoundary :
    logCanonicalDivisor (isDualizingComplex_properShriek g ω hω) s'
      (finiteBoundary hW g hg ⟨ω, hω⟩ Δ) = finitePullback g (logCanonicalDivisor hω s Δ) := by
  rw [logCanonicalDivisor, toRat_divisor_eq_finitePullback_add hW g hg hω s hs', finiteBoundary]
  ext x
  change (g.ramificationIndex x : ℚ) * (s.divisor hω).toRat (g x) + (_ : ℚ) +
    (g.ramificationIndex x * Δ (g x) - _) =
      g.ramificationIndex x * ((s.divisor hω).toRat (g x) + Δ (g x))
  ring

include hs' in
/-- **Proposition 9.18 (1)** (`prop:vanishing-finite-discrepancy`), the second claim: the
`ℚ`-divisor $K_V + \Delta_V$ is `ℚ`-Cartier. -/
@[paper Lan26m "prop:vanishing-finite-discrepancy" "(1, Q-Cartier)"]
theorem isRatCartier_logCanonicalDivisor_finiteBoundary
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) :
    IsRatCartier (logCanonicalDivisor (isDualizingComplex_properShriek g ω hω) s'
      (finiteBoundary hW g hg ⟨ω, hω⟩ Δ)) :=
  logCanonicalDivisor_finiteBoundary hW g hg hω s hs' ▸
    (ratCartierPullback_eq_and_isRatCartier g hg hΔ).2

end AlgebraicGeometry
