/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionPowerOverOpen/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.TensorSectionProduct.Basic
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Powers of a section over an open, in the tensor-power grading

A section `u` of `L ^⊗ n` over an open `U ⊆ X` has, for every `j`, a `(j+1)`-st power, a section of
`L ^⊗ (n (j+1))` over `U` with the same nonvanishing locus.

## Main definitions

* `DCAG.SectionPowerOverOpen.powObjIsoTensorPow`: the isomorphism `powObj A k ≅ A ^⊗ (k+1)`
  between the left-bracketed power `DCAG.TensorSectionPower.powObj` and
  `DCAG.Ample.tensorPowModule`.
* `DCAG.SectionPowerOverOpen.powSectionOnIso`: the isomorphism
  `powObj (L ^⊗ n) j ≅ L ^⊗ (n (j+1))`.
* `DCAG.SectionPowerOverOpen.powSectionOn`: the `(j+1)`-st power of a section of `L ^⊗ n` over
  an open `U`, as a section of `L ^⊗ (n (j+1))` over `U`.

## Main results

* `DCAG.SectionPowerOverOpen.nonvanishingLocusOn_congr`: the nonvanishing locus of a section
  over an open is unchanged by transport along an isomorphism of modules.
* `DCAG.SectionPowerOverOpen.nonvanishingLocusOn_powSectionOn` and its bundled form
  `DCAG.SectionPowerOverOpen.nonvanishingOpenOn_powSectionOn`: the power of a section over an
  open has the same nonvanishing locus as the section.
* `DCAG.SectionPowerOverOpen.nonvanishingLocus_powSectionOn_top` and its bundled form
  `DCAG.SectionPowerOverOpen.powNonvanishingOpen_powSectionOn_top`: the same statement for
  `U = ⊤`, phrased with `DCAG.Ample.nonvanishingLocus` and
  `DCAG.AmpleTheory.powNonvanishingOpen`.

## References

* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MonoidalCategory TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.Ample DCAG.ModuleStalk
open DCAG.AmpleEventualGeneration (tensorPowAdd)
open DCAG.NonvanishingLocusRestrict (nonvanishingLocusOn mem_nonvanishingLocusOn_iff
  nonvanishingLocusOn_top)
open DCAG.SectionPowerOpen (nonvanishingOpenOn coe_nonvanishingOpenOn)
open DCAG.SectionTensorFormula (tensorSection)
open DCAG.TensorSectionPower (powObj secPow)

universe u

namespace DCAG.SectionPowerOverOpen

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}}

/-! ### Transport of the nonvanishing locus of a section over an open -/

/-- A point of `U` is in the nonvanishing locus of the transport of `s` along `e` exactly when it
is in the nonvanishing locus of `s`. -/
theorem mem_nonvanishingLocusOn_congr_iff {A B : X.Modules} (e : A ≅ B) (U : X.Opens)
    (s : Γ(A, U)) {y : X} (hy : y ∈ U) :
    y ∈ nonvanishingLocusOn B U (e.hom.app U s) ↔ y ∈ nonvanishingLocusOn A U s := by
  rw [mem_nonvanishingLocusOn_iff B U hy, mem_nonvanishingLocusOn_iff A U hy,
    ← mapFun_germ e.hom y U hy, mem_maximalSmul_mapFun_iff]

/-- The nonvanishing locus of a section over an open is unchanged by transporting the section
along an isomorphism of `𝒪_X`-modules. -/
theorem nonvanishingLocusOn_congr {A B : X.Modules} (e : A ≅ B) (U : X.Opens) (s : Γ(A, U)) :
    nonvanishingLocusOn B U (e.hom.app U s) = nonvanishingLocusOn A U s :=
  Set.ext fun _ => ⟨fun h => (mem_nonvanishingLocusOn_congr_iff e U s h.1).mp h,
    fun h => (mem_nonvanishingLocusOn_congr_iff e U s h.1).mpr h⟩

/-! ### The two gradings of a tensor power -/

/-- The isomorphism `powObj A k ≅ A ^⊗ (k+1)` between the left-bracketed power
`DCAG.TensorSectionPower.powObj` and `DCAG.Ample.tensorPowModule`. -/
def powObjIsoTensorPow (A : X.Modules) [IsInvertibleModule X A] :
    (k : ℕ) → powObj A k ≅ tensorPowModule X A ((k + 1 : ℕ) : ℤ)
  | 0 => (tensorPowModuleOneIso X A).symm
  | k + 1 =>
    whiskerRightIso (powObjIsoTensorPow A k) A ≪≫
      whiskerLeftIso (tensorPowModule X A ((k + 1 : ℕ) : ℤ)) (tensorPowModuleOneIso X A).symm ≪≫
      tensorPowAdd (L := A) (a := ((k + 1 : ℕ) : ℤ)) (b := 1) (c := ((k + 2 : ℕ) : ℤ))
        (by push_cast; ring)

/-- The isomorphism `powObj (L ^⊗ n) j ≅ L ^⊗ (n (j+1))`. -/
def powSectionOnIso (L : X.Modules) [IsInvertibleModule X L] (n j : ℕ) :
    powObj (tensorPowModule X L (n : ℤ)) j ≅ tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ) :=
  powObjIsoTensorPow (tensorPowModule X L (n : ℤ)) j ≪≫
    DCAG.RelativeVeryAmple.tensorPowModulePowIso X L (n : ℤ) (j + 1) ≪≫
    DCAG.RelativeVeryAmple.tensorPowModuleCongr X L (by push_cast; ring)

/-! ### The power of a section over an open -/

/-- The `(j+1)`-st power of a section of `L ^⊗ n` over an open `U`, as a section of
`L ^⊗ (n (j+1))` over `U`. -/
def powSectionOn (L : X.Modules) [IsInvertibleModule X L] (n : ℕ) {U : X.Opens}
    (u : Γ(tensorPowModule X L (n : ℤ), U)) (j : ℕ) :
    Γ(tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ), U) :=
  (powSectionOnIso L n j).hom.app U (secPow (tensorPowModule X L (n : ℤ)) u j)

/-- The power of a section over an open has the same nonvanishing locus as the section. -/
theorem nonvanishingLocusOn_powSectionOn (L : X.Modules) [IsInvertibleModule X L] (n : ℕ)
    {U : X.Opens} (u : Γ(tensorPowModule X L (n : ℤ), U)) (j : ℕ) :
    nonvanishingLocusOn (tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ)) U (powSectionOn L n u j) =
      nonvanishingLocusOn (tensorPowModule X L (n : ℤ)) U u := by
  rw [powSectionOn, nonvanishingLocusOn_congr,
    DCAG.SectionPowerOpen.nonvanishingLocusOn_secPow]

/-- The power of a section over an open has the same nonvanishing open as the section. -/
theorem nonvanishingOpenOn_powSectionOn (L : X.Modules) [IsInvertibleModule X L] (n : ℕ)
    {U : X.Opens} (u : Γ(tensorPowModule X L (n : ℤ), U)) (j : ℕ) :
    nonvanishingOpenOn (tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ)) U (powSectionOn L n u j) =
      nonvanishingOpenOn (tensorPowModule X L (n : ℤ)) U u :=
  Opens.ext (nonvanishingLocusOn_powSectionOn L n u j)

/-- The power of a global section of `L ^⊗ n` has the same nonvanishing locus
`DCAG.Ample.nonvanishingLocus` as the section. -/
theorem nonvanishingLocus_powSectionOn_top (L : X.Modules) [IsInvertibleModule X L] (n : ℕ)
    (u : Γ(tensorPowModule X L (n : ℤ), ⊤)) (j : ℕ) :
    nonvanishingLocus (tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ)) (powSectionOn L n u j) =
      nonvanishingLocus (tensorPowModule X L (n : ℤ)) u := by
  rw [← nonvanishingLocusOn_top, ← nonvanishingLocusOn_top,
    nonvanishingLocusOn_powSectionOn]

end DCAG.SectionPowerOverOpen

end
