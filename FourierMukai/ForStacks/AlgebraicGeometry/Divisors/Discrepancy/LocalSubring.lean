/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.Defs
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LocalRing
public import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LocalSubring
public import StacksFrontier.AlgebraicGeometry.Properties.Excellent
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Discrepancy.LocalRing

/-!
# Discrepancies over an integral scheme and subrings of its function field

For a dominant morphism `h : Y ⟶ W` of integral schemes, the local ring of `Y` at a point is a
subring of the function field of `W`.  A discrepancy depends only on this subring if `W` is
separated.

## Main results

* `AlgebraicGeometry.localRingInFunctionField_eq_localSubring`: the comparison of the two notions of
  the local ring in the function field.
* `AlgebraicGeometry.discrepancy_eq_of_localSubring_eq`: the discrepancy.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Lemmas 9.13 (1) and
  10.9 (3).

## Tags

discrepancy, function field, birational morphism
-/

public section

open Order Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

universe u

namespace AlgebraicGeometry

variable {W Y Y' : Scheme.{u}} [IsIntegral W] [IsIntegral Y] [IsIntegral Y'] [IsNormal Y]
  [IsNormal Y']

/-- For a dominant morphism of integral schemes, the local ring at `y` in the stalk of `W` at the
generic point is the local ring at `y` in the function field of `W`. -/
theorem localRingInFunctionField_eq_localSubring [IsLocallyNoetherian Y] (h : Y ⟶ W) [IsDominant h]
    (y : Y) (hη : h (Y.componentGenericPoint y) = genericPoint W) :
    localRingInFunctionField h y hη = h.localSubring y := by
  have key : ∀ (z : W) (e : h (genericPoint Y) = z) (f : W.presheaf.stalk z),
      h.stalkMap _ (W.presheaf.stalkSpecializes (specializes_of_eq e) f) =
        (e ▸ h.stalkMap (genericPoint Y)).hom f := by
    rintro _ rfl f
    simp
  have hg : h (genericPoint Y) = genericPoint W :=
    ((tfae_isDominant_of_isIntegral h).out 1 2).1 ‹_›
  ext f
  rw [mem_localRingInFunctionField_iff_of_specializes hη Y.genericPoint_mem_genericPoints
    (genericPoint_specializes y) hg, Scheme.Hom.mem_localSubring_iff, key]
  rfl

/-- **Lemma 9.13 (1)** for a separated integral scheme `W`: if the local rings of `Y` at `y` and of
`Y'` at `y'` are the same subring of the function field of `W`, then the discrepancies at `y` and at
`y'` agree.  The two points have the same image in `W` because `W` is separated. -/
theorem discrepancy_eq_of_localSubring_eq [IsNoetherian W] [IsNormal W] [W.IsSeparated]
    [IsNoetherian Y] [IsNoetherian Y'] {ω : quasiCoherentDerivedCategory W}
    (hW : IsExcellentScheme W) (h : Y ⟶ W) (h' : Y' ⟶ W) [IsProper h] [IsProper h'] [IsDominant h]
    [IsDominant h'] (hh : IsBirational h) (hh' : IsBirational h') (hω : IsDualizingComplex ω.obj)
    (s : RationalSection ω.obj) {Δ : AlgebraicCycle W ℚ}
    (hΔ : IsRatCartier (logCanonicalDivisor hω s Δ)) {y : Y} {y' : Y'} (hy : coheight y = 1)
    (hy' : coheight y' = 1) (e : h.localSubring y = h'.localSubring y') :
    discrepancy h hh hω s hΔ y = discrepancy h' hh' hω s hΔ y' := by
  have hη : h (Y.componentGenericPoint y) = genericPoint W := by
    simpa [genericPoints_eq_singleton] using hh.bijOn.mapsTo (Y.componentGenericPoint y).2
  have hη' : h' (Y'.componentGenericPoint y') = genericPoint W := by
    simpa [genericPoints_eq_singleton] using hh'.bijOn.mapsTo (Y'.componentGenericPoint y').2
  have hR : localRingInFunctionField h y hη = localRingInFunctionField h' y' hη' := by
    rw [localRingInFunctionField_eq_localSubring, localRingInFunctionField_eq_localSubring, e]
  exact discrepancy_eq_of_localRing_eq hW h h' hh hh' hω s hΔ hy hy'
    (apply_eq_of_localRing_eq h h' hh hh' hη hη' hR) hη hη' hR

end AlgebraicGeometry
