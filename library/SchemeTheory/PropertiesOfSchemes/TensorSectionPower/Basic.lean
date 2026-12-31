/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorSectionPower/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.SectionTensorFormula.Scheme
public import SchemeTheory.PropertiesOfSchemes.AmplePullback.TensorPowerTensor
public import SchemeTheory.PropertiesOfSchemes.TensorSectionNonvanishing.Basic

/-!
# Powers of a section over an open as iterated products

## Main definitions

* `DCAG.TensorSectionPower.powObj`: the power `M ⊗ ⋯ ⊗ M` with `k + 1` factors, bracketed to the
  left.
* `DCAG.TensorSectionPower.secPow`: the power of a section of `M` over an open, as a section of
  `powObj M k`.

## Main results

* `DCAG.TensorSectionPower.isInvertibleModule_powObj`: the powers of an invertible module are
  invertible.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MonoidalCategory
open DCAG.Ample
open DCAG.SectionTensorFormula (tensorSection tensorSection_smul_left tensorSection_smul_right
  map_tensorSection)

universe u

namespace DCAG.TensorSectionPower

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.TensorSectionNonvanishing.isInvertibleModule_tensorObj

variable {X : Scheme.{u}}

/-- The tensor power of a module with `k + 1` factors, bracketed to the left; `powObj M 0` is
`M`. -/
def powObj (M : X.Modules) : ℕ → X.Modules
  | 0 => M
  | k + 1 => powObj M k ⊗ M

/-- The power `powObj M (k + 1)` is `powObj M k ⊗ M`. -/
theorem powObj_succ (M : X.Modules) (k : ℕ) : powObj M (k + 1) = powObj M k ⊗ M := rfl

/-- The powers of an invertible module are invertible. -/
instance isInvertibleModule_powObj (M : X.Modules) [IsInvertibleModule X M] (k : ℕ) :
    IsInvertibleModule X (powObj M k) := by
  induction k with
  | zero => exact ‹IsInvertibleModule X M›
  | succ k ih =>
      rw [powObj_succ]
      have : IsInvertibleModule X (powObj M k) := ih
      infer_instance

/-- The power with `k + 1` factors of a section over an open, as a section of `powObj M k`. -/
def secPow (M : X.Modules) {U : X.Opens} (u : Γ(M, U)) : (k : ℕ) → Γ(powObj M k, U)
  | 0 => u
  | k + 1 => tensorSection (powObj M k) M (secPow M u k) u

/-- The power `secPow M u 0` is `u`. -/
@[simp] theorem secPow_zero (M : X.Modules) {U : X.Opens} (u : Γ(M, U)) : secPow M u 0 = u := rfl

end DCAG.TensorSectionPower
