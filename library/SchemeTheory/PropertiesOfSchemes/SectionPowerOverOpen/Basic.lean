/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionPowerOverOpen/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.SectionPowerOpen
public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic

/-!
# Powers of a section over an open

Let `L` be an invertible module on a scheme `X`.

## Main definitions

* `DCAG.SectionPowerOverOpen.powSectionOnIso`: the isomorphism
  `powObj (L ^⊗ n) j ≅ L ^⊗ (n (j + 1))`.
* `DCAG.SectionPowerOverOpen.powSectionOn`: the power `u ^ (j + 1)` of a section `u` of `L ^⊗ n`
  over an open.

## Main results

* `DCAG.SectionPowerOverOpen.nonvanishingLocusOn_congr`: isomorphisms preserve the nonvanishing
  locus.
* `DCAG.SectionPowerOverOpen.nonvanishingLocusOn_powSectionOn`: a power of a section has the same
  nonvanishing locus as the section.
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

/-- The image of a section under an isomorphism does not vanish at a point if and only if the
section does not. -/
theorem mem_nonvanishingLocusOn_congr_iff {A B : X.Modules} (e : A ≅ B) (U : X.Opens)
    (s : Γ(A, U)) {y : X} (hy : y ∈ U) :
    y ∈ nonvanishingLocusOn B U (e.hom.app U s) ↔ y ∈ nonvanishingLocusOn A U s := by
  rw [mem_nonvanishingLocusOn_iff B U hy, mem_nonvanishingLocusOn_iff A U hy,
    ← mapFun_germ e.hom y U hy, mem_maximalSmul_mapFun_iff]

/-- The image of a section under an isomorphism has the same nonvanishing locus as the section. -/
theorem nonvanishingLocusOn_congr {A B : X.Modules} (e : A ≅ B) (U : X.Opens) (s : Γ(A, U)) :
    nonvanishingLocusOn B U (e.hom.app U s) = nonvanishingLocusOn A U s :=
  Set.ext fun _ ↦ ⟨fun h ↦ (mem_nonvanishingLocusOn_congr_iff e U s h.1).mp h,
    fun h ↦ (mem_nonvanishingLocusOn_congr_iff e U s h.1).mpr h⟩

/-- The isomorphism between `powObj A k` and `A ^⊗ (k + 1)`. -/
def powObjIsoTensorPow (A : X.Modules) [IsInvertibleModule X A] :
    (k : ℕ) → powObj A k ≅ tensorPowModule X A ((k + 1 : ℕ) : ℤ)
  | 0 => (tensorPowModuleOneIso X A).symm
  | k + 1 =>
    whiskerRightIso (powObjIsoTensorPow A k) A ≪≫
      whiskerLeftIso (tensorPowModule X A ((k + 1 : ℕ) : ℤ)) (tensorPowModuleOneIso X A).symm ≪≫
      tensorPowAdd (L := A) (a := ((k + 1 : ℕ) : ℤ)) (b := 1) (c := ((k + 2 : ℕ) : ℤ))
        (by push_cast; ring)

/-- The isomorphism between `powObj (L ^⊗ n) j` and `L ^⊗ (n (j + 1))`. -/
def powSectionOnIso (L : X.Modules) [IsInvertibleModule X L] (n j : ℕ) :
    powObj (tensorPowModule X L (n : ℤ)) j ≅ tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ) :=
  powObjIsoTensorPow (tensorPowModule X L (n : ℤ)) j ≪≫
    DCAG.RelativeVeryAmple.tensorPowModulePowIso X L (n : ℤ) (j + 1) ≪≫
    DCAG.RelativeVeryAmple.tensorPowModuleCongr X L (by push_cast; ring)

/-- The power `u ^ (j + 1)` of a section `u` of `L ^⊗ n` over an open, as a section of
`L ^⊗ (n (j + 1))`. -/
def powSectionOn (L : X.Modules) [IsInvertibleModule X L] (n : ℕ) {U : X.Opens}
    (u : Γ(tensorPowModule X L (n : ℤ), U)) (j : ℕ) :
    Γ(tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ), U) :=
  (powSectionOnIso L n j).hom.app U (secPow (tensorPowModule X L (n : ℤ)) u j)

/-- A power of a section over an open has the same nonvanishing locus as the section. -/
theorem nonvanishingLocusOn_powSectionOn (L : X.Modules) [IsInvertibleModule X L] (n : ℕ)
    {U : X.Opens} (u : Γ(tensorPowModule X L (n : ℤ), U)) (j : ℕ) :
    nonvanishingLocusOn (tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ)) U (powSectionOn L n u j) =
      nonvanishingLocusOn (tensorPowModule X L (n : ℤ)) U u := by
  rw [powSectionOn, nonvanishingLocusOn_congr,
    DCAG.SectionPowerOpen.nonvanishingLocusOn_secPow]

/-- A power of a section over an open has the same nonvanishing open as the section. -/
theorem nonvanishingOpenOn_powSectionOn (L : X.Modules) [IsInvertibleModule X L] (n : ℕ)
    {U : X.Opens} (u : Γ(tensorPowModule X L (n : ℤ), U)) (j : ℕ) :
    nonvanishingOpenOn (tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ)) U (powSectionOn L n u j) =
      nonvanishingOpenOn (tensorPowModule X L (n : ℤ)) U u :=
  Opens.ext (nonvanishingLocusOn_powSectionOn L n u j)

/-- A power of a global section has the same nonvanishing locus as the section. -/
theorem nonvanishingLocus_powSectionOn_top (L : X.Modules) [IsInvertibleModule X L] (n : ℕ)
    (u : Γ(tensorPowModule X L (n : ℤ), ⊤)) (j : ℕ) :
    nonvanishingLocus (tensorPowModule X L ((n * (j + 1) : ℕ) : ℤ)) (powSectionOn L n u j) =
      nonvanishingLocus (tensorPowModule X L (n : ℤ)) u := by
  rw [← nonvanishingLocusOn_top, ← nonvanishingLocusOn_top,
    nonvanishingLocusOn_powSectionOn]

end DCAG.SectionPowerOverOpen
