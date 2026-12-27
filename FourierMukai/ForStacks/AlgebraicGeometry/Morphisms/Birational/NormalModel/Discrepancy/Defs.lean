/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Discrepancy.Existence

/-!
# The discrepancy of a prime divisor of another model

Let `V` and `V'` be models of `X`, let `F` be a prime divisor of `V'`, and let `B` be a `ℚ`-divisor
on `V` such that $K_V + B$ is `ℚ`-Cartier.  This file defines the discrepancy $a(F, V, B)$.

## Main definitions

* `AlgebraicGeometry.NormalModel.discrepancy`: the number $a(F, V, B)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 10.9 (3).

## Tags

discrepancy, model
-/

@[expose] public section

open Order Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry.NormalModel

variable {X : Scheme.{u}} [IsIntegral X] [IsNoetherian X] [IsNormal X] [X.IsSeparated]
  {ω : quasiCoherentDerivedCategory X}

/-- **Lemma 10.9** (`lem:klt-models-transforms`), (3), the number $a(F, V, B)$: the coefficient of
$K_{V''} - p^*(K_V + B)$ at the strict transform of the prime divisor `F` of `V'` with generic point
`y`, for all morphisms `p` and `p'` from a model `V''` to `V` and `V'`.

Source statement: "Denote it by $a(F,V,B)$." -/
@[paper Lan26m "lem:klt-models-transforms-discrepancy" "(definition)"]
protected noncomputable def discrepancy (hX : IsExcellentScheme X) (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) {V V' : NormalModel X} {B : AlgebraicCycle V.scheme ℚ}
    (hB : IsRatCartier ((canonicalDivisor V.ρ V.isBirational hω s).toRat + B)) {y : V'.scheme}
    (hy : coheight y = 1) : ℚ :=
  (existsUnique_coeff_eq hX hω s hB hy).choose

end AlgebraicGeometry.NormalModel
