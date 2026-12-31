/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleBridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.MorphismsOfSchemes.PowerFamilyBridge.Ample

/-!
# The two definitions of ampleness agree

`DCAG.Ample.IsAmple` uses the tensor powers `DCAG.Ample.tensorPowModule` and global sections in
`Γ(M, ⊤)`, `AlgebraicGeometry.Scheme.Modules.IsAmple` the powers
`DCAG.SheafOfModules.TensorPower.tensorPower` and compatible families of sections.

## Main results

* `DCAG.AmpleBridge.nonvanishingLocus_sectionsOfTop`: the nonvanishing loci agree.
* `DCAG.AmpleBridge.isAmple_iff_isAmple`

## References

* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

namespace DCAG.AmpleBridge

variable {X : Scheme.{u}}

/-- An invertible module on a scheme is invertible on the underlying ringed space. -/
instance isInvertible_ringedSpace (M : X.Modules) [DCAG.Ample.IsInvertibleModule X M] :
    DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property M := ‹_›

/-- The tensor powers of an invertible module are invertible on the underlying ringed space. -/
instance isInvertible_tensorPowerModule (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]
    (n : ℤ) :
    DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
      (structureSheafRing X.toRingedSpace).property
      (DCAG.AmpleProjectiveImmersion.tensorPowerModule X L n) :=
  DCAG.SheafOfModules.TensorPower.isInvertible_tensorPower X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L n

/-- The nonvanishing locus of a global section is that of the compatible family of its
restrictions. -/
theorem nonvanishingLocus_sectionsOfTop (M : X.Modules) (m : Γ(M, ⊤)) :
    DCAG.SheafOfModules.nonvanishingLocus (X := X.toRingedSpace) M
        (DCAG.SheafOfModules.sectionsOfTop M m) =
      DCAG.Ample.nonvanishingLocus M m :=
  Set.ext fun x ↦
    (Iff.trans (not_congr (DCAG.NonvanishingPullback.mem_maximalSmul_iff M x _))
      (DCAG.SheafOfModules.mem_nonvanishingLocus_sectionsOfTop_iff
        (X := X.toRingedSpace) M m x).symm).symm

/-- The two definitions of ampleness of an invertible module on a scheme agree. -/
theorem isAmple_iff_isAmple (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] :
    DCAG.Ample.IsAmple X L ↔ AlgebraicGeometry.Scheme.Modules.IsAmple X L := by
  rw [← DCAG.PowerFamilyBridge.isAmpleForPowers_tensorPowerModule_iff X L]
  refine and_congr_right fun _ ↦ forall_congr' fun x ↦ exists_congr fun n ↦
    and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨s, U, hU, hxU, hUaff⟩
    obtain rfl : DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace)
        (DCAG.AmpleProjectiveImmersion.tensorPowerModule X L (n : ℤ))
        (DCAG.SheafOfModules.sectionsOfTop _ s) = U :=
      Opens.ext ((nonvanishingLocus_sectionsOfTop _ s).trans hU.symm)
    exact ⟨DCAG.SheafOfModules.sectionsOfTop _ s, hxU, hUaff⟩
  · rintro ⟨s, hxs, haff⟩
    refine ⟨PresheafOfModules.sections.eval s (op ⊤),
      DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) _ s, ?_, hxs, haff⟩
    exact (DCAG.SheafOfModules.nonvanishingLocus_sectionsOfTop_eval
        (X := X.toRingedSpace) _ s).symm.trans
      (nonvanishingLocus_sectionsOfTop (X := X) _ (PresheafOfModules.sections.eval s (op ⊤)))

end DCAG.AmpleBridge
