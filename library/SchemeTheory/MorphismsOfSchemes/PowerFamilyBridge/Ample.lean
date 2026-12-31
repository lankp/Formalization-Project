/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PowerFamilyBridge/Ample.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.ProjectiveSpectrum.Topology
public import Preliminaries.CommutativeAlgebra.HomogeneousLocalization.BaseAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmpleTensorPower.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.PowerFamilyBridge.Basic

/-!
# The constructions of the tensor powers of an invertible module

The tensor powers `DCAG.AmpleProjectiveImmersion.tensorPowerModule`, `DCAG.Ample.tensorPowModule`
and `AlgebraicGeometry.Scheme.Modules.tensorPowerModules` of an invertible module on a scheme are
isomorphic in every integer degree. So ampleness is the same for all of them.

## Main definitions

* `DCAG.PowerFamilyBridge.tensorPowerModuleIso`,
  `DCAG.PowerFamilyBridge.invertibleTensorPowerModuleIso`: the isomorphisms.

## Main results

* `DCAG.PowerFamilyBridge.isAmpleForPowers_tensorPowerModule_iff`,
  `DCAG.PowerFamilyBridge.modulesIsAmple_of_isAmple`,
  `DCAG.PowerFamilyBridge.isAmple_of_modulesIsAmple`: ampleness.
* `DCAG.PowerFamilyBridge.hasImmersionTwist_congr`,
  `DCAG.PowerFamilyBridge.eventualImmersionTwist_congr`: immersions into projective space that pull
  back `𝒪(1)` to a given module depend only on the isomorphism class.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.PowerFamilyBridge

/-! ### The comparison on a scheme -/

/-- The tensor powers `tensorPowerModule X L n` and `DCAG.Ample.tensorPowModule X L n` are
isomorphic. -/
def tensorPowerModuleIso (X : Scheme.{u}) (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]
    (n : ℤ) : tensorPowerModule X L n ≅ DCAG.Ample.tensorPowModule X L n :=
  tensorPowerIsoTensorPow X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L n

/-- An invertible module is ample if and only if it is ample for the tensor powers
`tensorPowerModule`. -/
theorem isAmpleForPowers_tensorPowerModule_iff (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] :
    DCAG.Ample.IsAmpleForPowers X (tensorPowerModule X L) ↔ DCAG.Ample.IsAmple X L :=
  DCAG.RelativeVeryAmple.isAmpleForPowers_congr_nat fun n => tensorPowerModuleIso X L (n : ℤ)

/-! ### Immersions into projective space -/

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Whether there is an immersion into a projective space over `S` that pulls `𝒪(1)` back to `M`
depends only on the isomorphism class of `M`. -/
theorem hasImmersionTwist_congr {M M' : X.Modules} (e : M ≅ M') :
    HasImmersionTwist f M ↔ HasImmersionTwist f M' := by
  constructor
  · rintro ⟨n, g, hi, ⟨d⟩⟩
    exact ⟨n, g, hi, ⟨e.symm ≪≫ d⟩⟩
  · rintro ⟨n, g, hi, ⟨d⟩⟩
    exact ⟨n, g, hi, ⟨e ≪≫ d⟩⟩

/-- Families of modules that are isomorphic in every nonnegative degree satisfy
`EventualImmersionTwist` at the same time. -/
theorem eventualImmersionTwist_congr {pow pow' : ℤ → X.Modules}
    (e : ∀ d : ℕ, pow (d : ℤ) ≅ pow' (d : ℤ)) :
    EventualImmersionTwist f pow ↔ EventualImmersionTwist f pow' := by
  have key : ∀ p q : ℤ → X.Modules, (∀ d : ℕ, p (d : ℤ) ≅ q (d : ℤ)) →
      EventualImmersionTwist f p → EventualImmersionTwist f q := by
    rintro p q g ⟨d₀, hd₀, hd⟩
    exact ⟨d₀, hd₀, fun d hdd => (hasImmersionTwist_congr f (g d)).mp (hd d hdd)⟩
  exact ⟨key pow pow' e, key pow' pow fun d => (e d).symm⟩

/-! ### Ampleness -/

section Compare

variable (X : Scheme.{u}) (L : X.Modules)
  [DCAG.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- The tensor powers `AlgebraicGeometry.Scheme.Modules.tensorPowerModules L n` and
`DCAG.Ample.tensorPowModule X L n` are isomorphic. -/
def invertibleTensorPowerModuleIso (n : ℤ) :
    AlgebraicGeometry.Scheme.Modules.tensorPowerModules L n
      ≅ DCAG.Ample.tensorPowModule X L n :=
  tensorPowerModuleIso X L n

/-- A module ample in the sense of `DCAG.Ample.IsAmple` is ample in the sense of
`AlgebraicGeometry.Scheme.Modules.IsAmple`. -/
theorem modulesIsAmple_of_isAmple (h : DCAG.Ample.IsAmple X L) :
    AlgebraicGeometry.Scheme.Modules.IsAmple X L := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨n, hn, s, U, hU, hxU, hUaff⟩ := h.2 x
  set M := AlgebraicGeometry.Scheme.Modules.tensorPowerModules L (n : ℤ) with hM
  let e : M ≅ DCAG.Ample.tensorPowModule X L (n : ℤ) :=
    invertibleTensorPowerModuleIso X L (n : ℤ)
  refine ⟨n, hn, (DCAG.NonvanishingSpelling.sectionsEquiv X M).symm (e.symm.hom.app ⊤ s), ?_, ?_⟩
  all_goals
    have key : DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) M
          ((DCAG.NonvanishingSpelling.sectionsEquiv X M).symm (e.symm.hom.app ⊤ s)) = U :=
      TopologicalSpace.Opens.ext
        (((DCAG.NonvanishingSpelling.stalkNonvanishingLocus_symm_eq X M _).trans
          (DCAG.Ample.nonvanishingLocus_congr e.symm s)).trans hU.symm)
  · exact key.ge hxU
  · exact key ▸ hUaff

/-- A module ample in the sense of `AlgebraicGeometry.Scheme.Modules.IsAmple` is ample in the sense
of `DCAG.Ample.IsAmple`. -/
theorem isAmple_of_modulesIsAmple (h : AlgebraicGeometry.Scheme.Modules.IsAmple X L) :
    DCAG.Ample.IsAmple X L := by
  refine ⟨h.1, fun x => ?_⟩
  obtain ⟨n, hn, t, hxt, haff⟩ := h.2 x
  set M := AlgebraicGeometry.Scheme.Modules.tensorPowerModules L (n : ℤ) with hM
  let e : M ≅ DCAG.Ample.tensorPowModule X L (n : ℤ) :=
    invertibleTensorPowerModuleIso X L (n : ℤ)
  refine ⟨n, hn, e.hom.app ⊤ (DCAG.NonvanishingSpelling.sectionsEquiv X M t),
    DCAG.SheafOfModules.nonvanishingOpen (X := X.toRingedSpace) M t, ?_, hxt, haff⟩
  exact (DCAG.NonvanishingSpelling.stalkNonvanishingLocus_eq X M t).trans
    (DCAG.Ample.nonvanishingLocus_congr e _).symm

end Compare

end DCAG.PowerFamilyBridge

end
