/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PowerFamilyBridge/Ample.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.TensorPowerBridge
public import SchemeTheory.MorphismsOfSchemes.AmpleProjectiveImmersion.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeVeryAmple.TensorPower
public import SchemeTheory.PropertiesOfSchemes.AmpleTensorPower.Basic
public import SchemeTheory.PropertiesOfSchemes.NonvanishingSpelling.Basic
public import SchemeTheory.PropertiesOfSchemes.PowerFamilyBridge.Basic

/-!
# The two families of tensor powers on a scheme, and Stacks Tag 01VS

On a scheme `X`, the two constructions of the integer tensor powers of an invertible sheaf of
modules, `DCAG.AmpleProjectiveImmersion.tensorPowerModule` (Stacks Tag 01CU) and
`DCAG.Ample.tensorPowModule`, are isomorphic in every integer degree. Consequently ampleness,
and the conditions `DCAG.AmpleProjectiveImmersion.EventualImmersionTwist` and
`DCAG.AmpleProjectiveImmersion.ImmersionTwistGap` of Stacks Tag 01VS, do not depend on the family
used, and the two forms of Tag 01VS, one for each family, follow from the same hypothesis.

## Main definitions

* `DCAG.PowerFamilyBridge.tensorPowerModuleIso`: the comparison of the two families on a
  scheme, in every integer degree.
* `DCAG.PowerFamilyBridge.invertibleTensorPowerModuleIso`: the same comparison, from
  `AlgebraicGeometry.Scheme.Modules.tensorPowerModules`.

## Main results

* `DCAG.PowerFamilyBridge.isAmpleForPowers_tensorPowerModule_iff`: Stacks Tag 01PS over
  `DCAG.AmpleProjectiveImmersion.tensorPowerModule` is `DCAG.Ample.IsAmple`.
* `DCAG.PowerFamilyBridge.hasImmersionTwist_congr`,
  `DCAG.PowerFamilyBridge.eventualImmersionTwist_congr`,
  `DCAG.PowerFamilyBridge.immersionTwistGap_iff`: Tag 01VS's per-degree conclusion, its eventual
  form, and `ImmersionTwistGap` depend on the family only through the isomorphism classes of its
  nonnegative members.

## References

* [Stacks Project, Tag 01VS](https://stacks.math.columbia.edu/tag/01VS)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AmpleProjectiveImmersion

universe u

namespace DCAG.PowerFamilyBridge

/-! ### The comparison on a scheme -/

/-- **The two constructions of the integer tensor powers agree on a scheme, in every integer
degree.** On the left `DCAG.AmpleProjectiveImmersion.tensorPowerModule`, which is Stacks Tag
01CU's `DCAG.SheafOfModules.TensorPower.tensorPower`; on the right
`DCAG.Ample.tensorPowModule`, which is `AlgebraicGeometry.SheafOfModules.tensorPow`.

This is `DCAG.PowerFamilyBridge.tensorPowerIsoTensorPow` at `X.presheaf`. -/
def tensorPowerModuleIso (X : Scheme.{u}) (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L]
    (n : ℤ) : tensorPowerModule X L n ≅ DCAG.Ample.tensorPowModule X L n :=
  tensorPowerIsoTensorPow X.presheaf
    (DCAG.SheafInternalHom.isSheaf_structureRingPresheaf X) L n

/-- **Stacks Tag 01PS over Tag 01CU's family of tensor powers.** `DCAG.Ample.IsAmple` is
`DCAG.Ample.IsAmpleForPowers` at `DCAG.Ample.tensorPowModule`; the same predicate at
`DCAG.AmpleProjectiveImmersion.tensorPowerModule` is the same condition. -/
theorem isAmpleForPowers_tensorPowerModule_iff (X : Scheme.{u}) (L : X.Modules)
    [DCAG.Ample.IsInvertibleModule X L] :
    DCAG.Ample.IsAmpleForPowers X (tensorPowerModule X L) ↔ DCAG.Ample.IsAmple X L :=
  DCAG.RelativeVeryAmple.isAmpleForPowers_congr_nat fun n => tensorPowerModuleIso X L (n : ℤ)

/-! ### Tag 01VS depends on its family only through isomorphism classes -/

variable {X S : Scheme.{u}} (f : X ⟶ S)

/-- Tag 01VS's per-degree conclusion is an invariant of the isomorphism class of the module. -/
theorem hasImmersionTwist_congr {M M' : X.Modules} (e : M ≅ M') :
    HasImmersionTwist f M ↔ HasImmersionTwist f M' := by
  constructor
  · rintro ⟨n, g, hi, ⟨d⟩⟩
    exact ⟨n, g, hi, ⟨e.symm ≪≫ d⟩⟩
  · rintro ⟨n, g, hi, ⟨d⟩⟩
    exact ⟨n, g, hi, ⟨e ≪≫ d⟩⟩

/-- **Tag 01VS's eventual conclusion depends on the family only in the nonnegative degrees**: a
degreewise isomorphism in the degrees `d : ℕ` transfers
`DCAG.AmpleProjectiveImmersion.EventualImmersionTwist`. -/
theorem eventualImmersionTwist_congr {pow pow' : ℤ → X.Modules}
    (e : ∀ d : ℕ, pow (d : ℤ) ≅ pow' (d : ℤ)) :
    EventualImmersionTwist f pow ↔ EventualImmersionTwist f pow' := by
  have key : ∀ p q : ℤ → X.Modules, (∀ d : ℕ, p (d : ℤ) ≅ q (d : ℤ)) →
      EventualImmersionTwist f p → EventualImmersionTwist f q := by
    rintro p q g ⟨d₀, hd₀, hd⟩
    exact ⟨d₀, hd₀, fun d hdd => (hasImmersionTwist_congr f (g d)).mp (hd d hdd)⟩
  exact ⟨key pow pow' e, key pow' pow fun d => (e d).symm⟩

/-- **`ImmersionTwistGap` is the same condition for both power families**: each side is
`DCAG.AmpleProjectiveImmersion.ImmersionTwistGap` for one of the two constructions of the
tensor powers. -/
theorem immersionTwistGap_iff (L : X.Modules) [DCAG.Ample.IsInvertibleModule X L] :
    ImmersionTwistGap f L (tensorPowerModule X L) ↔
      ImmersionTwistGap f L (DCAG.Ample.tensorPowModule X L) :=
  forall_congr' fun _ => forall_congr' fun _ =>
    eventualImmersionTwist_congr f fun d => tensorPowerModuleIso X L (d : ℤ)

/-! ### The two ampleness predicates of Stacks Tag 01PS are the same condition -/

section Compare

variable (X : Scheme.{u}) (L : X.Modules)
  [AlgebraicGeometry.SheafOfModules.IsInvertible X.toRingedSpace.presheaf
    (structureSheafRing X.toRingedSpace).property L]

/-- **The comparison of the tensor powers, in the third of the library's three spellings.**
`DCAG.SheafOfModules.Invertible.tensorPower`, which
`AlgebraicGeometry.Scheme.Modules.IsAmple` is stated over, against `DCAG.Ample.tensorPowModule`,
which `DCAG.Ample.IsAmple` is stated over. The first is
`DCAG.SheafOfModules.TensorPower.tensorPower` on the nose, so this is
`DCAG.PowerFamilyBridge.tensorPowerModuleIso` composed with that identification. -/
def invertibleTensorPowerModuleIso (n : ℤ) :
    AlgebraicGeometry.Scheme.Modules.tensorPowerModules L n
      ≅ DCAG.Ample.tensorPowModule X L n :=
  eqToIso (C := X.Modules) (DCAG.SheafOfModules.Invertible.tensorPower_eq_tensorPower
      X.toRingedSpace.presheaf (structureSheafRing X.toRingedSpace).property L n) ≪≫
    tensorPowerModuleIso X L n

/-- **Ampleness over `DCAG.Ample.tensorPowModule` implies ampleness over
`DCAG.SheafOfModules.Invertible.tensorPower`.** -/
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

/-- **Ampleness over `DCAG.SheafOfModules.Invertible.tensorPower` implies ampleness over
`DCAG.Ample.tensorPowModule`.** -/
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
