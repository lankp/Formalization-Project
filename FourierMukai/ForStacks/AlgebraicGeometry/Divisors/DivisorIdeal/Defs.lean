/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic

/-!
# The ideal sheaf of an antieffective divisor

For a divisor `D ≤ 0` with integral coefficients on a normal scheme `W`, the module
$\mathcal{O}_W(D)$ is an ideal of $\mathcal{O}_W$: its sections are the functions whose order along
every prime divisor `F` is at least $-\operatorname{coeff}_F(D)$.

## Main definitions

* `AlgebraicGeometry.divisorIdeal`: the ideal sheaf $\mathcal{O}_W(D)$.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Remark 10.15.

## Tags

Weil divisor, ideal sheaf
-/

@[expose] public section

open TopologicalSpace Order

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}}

/-- The ideal sheaf $\mathcal{O}_W(D)$ of a divisor `D ≤ 0`: over an affine open subset `U` its
sections are the functions which lie in the power $\mathfrak{m}_x^{-D(x)}$ of the maximal ideal of
the local ring at every point `x` of `U` of codimension one.  A positive coefficient of `D` counts
as zero.  The sections are described in `AlgebraicGeometry.mem_ideal_divisorIdeal_iff`. -/
noncomputable def divisorIdeal (D : AlgebraicCycle W ℤ) : W.IdealSheafData :=
  .ofIdeals fun U ↦ ⨅ (x : W) (hx : x ∈ U.1) (_ : coheight x = 1),
    (IsLocalRing.maximalIdeal (W.presheaf.stalk x) ^ (-D x).toNat).comap
      (W.presheaf.germ U.1 x hx).hom

end AlgebraicGeometry
