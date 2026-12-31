/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/RegularFlatRingMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Mathlib.RingTheory.RingHom.Flat

/-!
# Nonzerodivisors and flat ring maps

## Main results

* `AlgebraicGeometry.isRegular_map_of_flat`: a flat ring map maps nonzerodivisors to
  nonzerodivisors.
-/

@[expose] public section

namespace AlgebraicGeometry

/-- A nonzerodivisor stays a nonzerodivisor along a flat ring map. -/
theorem isRegular_map_of_flat {R A : Type*} [CommRing R] [CommRing A]
    (φ : R →+* A) (hφ : φ.Flat) {t : R} (ht : IsRegular t) :
    IsRegular (φ t) := by
  algebraize [φ]
  let _ : Module.Flat R A := hφ
  apply (Commute.isRegular_iff (fun b ↦ mul_comm (φ t) b)).2
  have hs : IsSMulRegular A (φ t) := IsSMulRegular.of_flat (S := A) ht.left
  simpa only [IsSMulRegular, IsLeftRegular, smul_eq_mul] using hs

end AlgebraicGeometry

end
