/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.Divisors.Immersion
import SchemeTheory.Divisors.Affine
import SchemeTheory.Divisors.BaseChange
import SchemeTheory.Divisors.EffectiveCartierAffineLocal
import SchemeTheory.Divisors.RegularOpenIndependence

/-!
# The inclusion of an effective Cartier divisor is a regular immersion

## Main results

* `DCAG.Divisors.isRegularImmersion_of_isEffectiveCartierDivisor`.

## References

* [Stacks Project, Tag 01WQ](https://stacks.math.columbia.edu/tag/01WQ)
* [Stacks Project, Tag 063J](https://stacks.math.columbia.edu/tag/063J)
-/

public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.AlgebraicGeometry DCAG.AlgebraicGeometry.RegularIdealSheaf

universe u

namespace DCAG.Divisors

/-- The inclusion of an effective Cartier divisor is a regular immersion. -/
theorem isRegularImmersion_of_isEffectiveCartierDivisor {V P : Scheme.{u}} (i : V ⟶ P)
    [IsClosedImmersion i] (h : IsEffectiveCartierDivisor i.ker) : IsRegularImmersion i := by
  have hi : IsRegularIdealSheaf P.toRingedSpace (definingIdealOfHom i) := by
    refine isRegularIdealSheaf_of_exists_affine_generators P _ fun x _ ↦ ?_
    obtain ⟨U, hU, hx, f, hf, hker⟩ :=
      exists_affineOpen_ideal_eq_span_of_isEffectiveCartierDivisor i.ker h x
    refine ⟨U, hU, hx, 1, fun _ ↦ f, ?_, ?_⟩
    · refine isGeneratedByOn_definingIdealOfHom_of_ker_app_eq_span i hU (fun _ ↦ f) ?_
      rw [Set.range_const, ← hker, Scheme.Hom.ker_apply]
    · exact (RingTheory.Sequence.isWeaklyRegular_singleton_iff _ _).2 hf.left
  have : IsClosedImmersion (i.liftCoborder ≫ i.coborderRange.ι) := by
    rw [i.liftCoborder_ι]
    infer_instance
  refine (isRegularIdealSheaf_comp_open_iff i.liftCoborder i.coborderRange.ι).1 ?_
  convert hi
  exact i.liftCoborder_ι

end DCAG.Divisors
