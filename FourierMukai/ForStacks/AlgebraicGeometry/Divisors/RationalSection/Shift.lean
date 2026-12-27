/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.CohomologyPullback.ShiftQCoh
public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Divisor
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.ModuleOrder.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Basic

/-!
# Rational sections of a shift of a dualizing complex

## Main definitions

* `AlgebraicGeometry.RationalSection.shift`: a rational section of $\omega$ as a rational section of
  $\omega[n]$, by $\mathcal{H}^{m - n}(\omega[n]) = \mathcal{H}^m(\omega)$.

## Main results

* `AlgebraicGeometry.RationalSection.divisor_shift`: both define the same canonical divisor.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemma 9.10 (3).
-/

@[expose] public section

open CategoryTheory Order
open Stacks.Duality Stacks.ModuleSkyscraper
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.Modules

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W : Scheme.{u}} {ω : quasiCoherentDerivedCategory W}

/-- The rational section of $\omega[n]$ given by a rational section of $\omega$, by
$\mathcal{H}^{m - n}(\omega[n]) = \mathcal{H}^m(\omega)$. -/
noncomputable def RationalSection.shift (s : RationalSection ω.obj) (n : ℤ) :
    RationalSection (ω⟦n⟧).obj where
  degree η := s.degree η - n
  val η := (modulesStalkFunctor W η.1).map
    (cohomologyShiftIso ω (add_sub_cancel n (s.degree η))).inv (s.val η)
  ne_zero η h := s.ne_zero η <| LinearEquiv.map_eq_zero_iff ((modulesStalkFunctor W η.1).mapIso
    (cohomologyShiftIso ω (add_sub_cancel n (s.degree η))).symm).toLinearEquiv |>.1 h

/-- A rational section of $\omega$ and the one of $\omega[n]$ given by it define the same canonical
divisor. -/
theorem RationalSection.divisor_shift [IsNormal W] [IsLocallyNoetherian W]
    (hω : IsDualizingComplex ω.obj) (n : ℤ) (hω' : IsDualizingComplex (ω⟦n⟧).obj)
    (s : RationalSection ω.obj) : (s.shift n).divisor hω' = s.divisor hω :=
  ((s.shift n).eq_divisor hω' (s.isWeilDivisor_divisor hω) fun _ hx ↦
    (s.isOrderAt_divisor hω hx).map (cohomologyShiftIso ω _).inv).symm

end AlgebraicGeometry
