/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmplePowers/TensorPowerAmple.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FinGenFromCover.Powers
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmpleAffineAvoidance.Powers
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Basic

/-!
# Powers of an ample module

## Main results

* `DCAG.AmplePowers.isAmple_tensorPowModule_of_isAmple`: a positive power of an ample invertible
  module is ample ([Stacks, Tag 01PT]).

## References

* [Stacks Project, Tag 01PT](https://stacks.math.columbia.edu/tag/01PT)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.Ample AlgebraicGeometry.SheafOfModules
open DCAG.AmpleFiniteAvoidance DCAG.GradedSections

universe u

namespace DCAG.AmplePowers

/-- A positive power of an ample invertible module is ample ([Stacks, Tag 01PT]). -/
@[ega "II 4.5.6" "(i)"]
theorem isAmple_tensorPowModule_of_isAmple {X : Scheme.{u}} (L : X.Modules)
    [IsInvertibleModule X L] (d : ℕ) (hd : 1 ≤ d) (hL : IsAmple X L) :
    IsAmple X (tensorPowModule X L (d : ℤ)) := by
  refine ⟨hL.1, fun x ↦ ?_⟩
  obtain ⟨m, hm, s, U, hU, hxU, hUaff⟩ := hL.2 x
  obtain ⟨a, ha⟩ := DCAG.AmpleFiniteAvoidance.exists_powSections_nvLocus_eq L m s
  obtain ⟨b, hb⟩ := DCAG.AmpleAffineAvoidance.exists_pow_of_dvd L a
    (Dvd.intro_left d rfl)
    (Nat.mul_pos (by lia) (by lia))
  obtain ⟨t, ht⟩ := DCAG.SectionExtension.exists_tensorPow_section_nonvanishingLocus_eq L (d * m) b
  have e : tensorPowModule X (tensorPowModule X L (d : ℤ)) (m : ℤ) ≅
      tensorPowModule X L ((d * m : ℕ) : ℤ) :=
    DCAG.RelativeVeryAmple.tensorPowModulePowIso X L (d : ℤ) m ≪≫
      DCAG.RelativeVeryAmple.tensorPowModuleCongr X L
        (show (d : ℤ) * (m : ℤ) = ((d * m : ℕ) : ℤ) by push_cast; ring)
  refine ⟨m, hm, e.inv.app ⊤ t, U, ?_, hxU, hUaff⟩
  rw [hU, ← ha, ← hb, ← ht]
  exact (nonvanishingLocus_congr e.symm t).symm

end DCAG.AmplePowers
