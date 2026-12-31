/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingProjOverlap/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleEventualGeneration.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample

/-!
# Powers in the section ring

## Main results

* `DCAG.SectionRingProjOverlap.of_pow_eq_of_powSec`: the `k`-th power of a homogeneous element of
  the section ring `⨁ Γ(X, L^⊗ n)` is the section `a^k` of `L^⊗ (d * k)`.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01PZ](https://stacks.math.columbia.edu/tag/01PZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open DCAG.Ample DCAG.GradedSections DCAG.AmpleFiniteAvoidance
open DCAG.SectionExtension (powSec powSec_zero powSec_succ nvLocus_powSec_of_one_le)

universe u

namespace DCAG.SectionRingProjOverlap

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules)

/-- The `k`-th power in the section ring of a homogeneous element `a` of degree `d` is
`powSec L a k`, in degree `d * k`. -/
theorem of_pow_eq_of_powSec {d : ℕ} (a : powSections L d) (k : ℕ) :
    DirectSum.of (powSections L) d a ^ k
      = DirectSum.of (powSections L) (d * k) (powSec L a k) := by
  induction k with
  | zero =>
      rw [pow_zero, powSec_zero]
      exact (DirectSum.of_zero_one (powSections L)).symm
  | succ k ih =>
      have hmul : DirectSum.of (powSections L) (d * k) (powSec L a k) *
            DirectSum.of (powSections L) d a
          = DirectSum.of (powSections L) (d * k + d) (mul (powSec L a k) a) :=
        DirectSum.of_mul_of (powSec L a k) a
      rw [pow_succ, ih]
      exact hmul

end DCAG.SectionRingProjOverlap
