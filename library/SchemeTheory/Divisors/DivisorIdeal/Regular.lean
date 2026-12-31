/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

import Mathlib.Algebra.Homology.DerivedCategory.KProjective
import Mathlib.Algebra.Module.StablyFree.FreeOfInvertible
import Mathlib.CategoryTheory.Abelian.Projective.Extend
import Mathlib.Order.Interval.Finset.Box
import Mathlib.RingTheory.Ideal.UFD
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Square
import Preliminaries.MoreOnAlgebra.Grothendieck.Determinant
import Preliminaries.MoreOnAlgebra.Grothendieck.PerfectComplex
import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import SchemeTheory.Divisors.DivisorIdeal.Basic
public import SchemeTheory.Divisors.RatCartier.Regular
import SchemeTheory.PropertiesOfSchemes.RegularCharacterization

/-!
# The ideal of a rounded divisor on a regular scheme

On a regular locally Noetherian scheme every Weil divisor is locally principal.  Hence for an
effective `ℚ`-divisor `G` the ideal $\mathcal{O}_Y(-\lceil G \rceil)$ is invertible.

## Main results

* `AlgebraicGeometry.AlgebraicCycle.IsWeilDivisor.isLocallyPrincipal_of_isRegular`: Weil divisors on
  regular schemes are locally principal.
* `AlgebraicGeometry.isEffectiveCartierDivisor_divisorIdeal_neg_roundUp`: the ideal of
  $-\lceil G \rceil$ is invertible.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 10.15.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AG0 and 0AGA.

## Tags

regular scheme, Cartier divisor, invertible ideal
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

variable {Y : Scheme.{u}} [IsNormal Y] [IsLocallyNoetherian Y]

/-- The Weil divisors on a regular scheme are Cartier ([Stacks, Tags 0AG0 and 0AGA]). -/
theorem AlgebraicCycle.IsWeilDivisor.isLocallyPrincipal_of_isRegular {D : AlgebraicCycle Y ℤ}
    (hD : D.IsWeilDivisor) (hY : IsRegular Y) : D.IsLocallyPrincipal := fun x ↦ by
  have := (((isRegular_tfae Y).out 1 2 rfl rfl).1 hY).2 x
  have := IsRegularLocalRing.uniqueFactorizationMonoid (Y.presheaf.stalk x)
  exact hD.exists_isLocalEquation_one x

/-- **Remark 10.15** (`rem:klt-models-round`), the first claim: for an effective `ℚ`-divisor `G` on
a regular scheme `Y`, the ideal $\mathcal{O}_Y(-\lceil G \rceil)$ of $\mathcal{O}_Y$ is invertible.
In AxiomMath's words, it is the ideal of an effective Cartier divisor.

Source statement: "Let $G$ be an effective $\mathbb{Q}$-divisor on a regular integral Noetherian
scheme $Y$. The Weil divisors on $Y$ are Cartier [Stacks, Tags 0AG0 and 0AGA]. Hence,
$\mathcal{O}_Y(-\lceil G \rceil)$ is an invertible ideal of $\mathcal{O}_Y$." -/
@[paper Lan26m "rem:klt-models-round" "(invertible)"]
theorem isEffectiveCartierDivisor_divisorIdeal_neg_roundUp (hY : IsRegular Y)
    {G : AlgebraicCycle Y ℚ} (hG : G.IsWeilDivisor) (h0 : 0 ≤ G) :
    DCAG.Divisors.IsEffectiveCartierDivisor (divisorIdeal (-G.roundUp)) := by
  refine isEffectiveCartierDivisor_divisorIdeal
    (hG.roundUp.isLocallyPrincipal_of_isRegular hY).neg fun x ↦ ?_
  have h1 : 0 ≤ ⌈G x⌉ := Int.ceil_nonneg (h0 x)
  simpa using h1

end AlgebraicGeometry
