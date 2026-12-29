/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Discrepancy.Defs
public import Preliminaries.Tags.Attribute

/-!
# The divisor which makes a model crepant

## Main definitions

* `AlgebraicGeometry.crepantDivisor`: the divisor $B$ with $K_Y + B = h^*(K_W + \Delta)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.13 (3).
-/

@[expose] public noncomputable section

open CategoryTheory Order
open DCAG.Duality AlgebraicGeometry.Scheme

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y : Scheme.{u}} [IsNoetherian W] [IsNormal W] [IsNoetherian Y] [IsNormal Y]
  {ω : quasiCoherentDerivedCategory W}

/-- **Lemma 9.13 (3)** (`lem:vanishing-discrepancies`), the divisor `B`.

Source statement: "Set $B := h^\ast(K_W+\Delta) - K_Y$."

By `AlgebraicGeometry.logCanonicalDivisor_crepantDivisor` it satisfies
$K_Y + B = h^*(K_W + \Delta)$. -/
@[paper Lan26m "lem:vanishing-discrepancies" "(3, the divisor B)"]
def crepantDivisor (h : Y ⟶ W) [IsProper h] (hh : IsBirational h) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) {Δ : AlgebraicCycle W ℚ}
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) : AlgebraicCycle Y ℚ :=
  ratCartierPullback h hh.isMaximallyDominating hΔ - (canonicalDivisor h hh hω s).toRat

end AlgebraicGeometry
