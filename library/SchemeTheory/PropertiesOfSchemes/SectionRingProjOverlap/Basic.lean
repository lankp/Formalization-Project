/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionRingProjOverlap/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Ample
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic

/-!
# `X_a` and `D₊(a)`: the overlap calculus of the charts of `X ⟶ Proj Γ_*(X, L)`

Let `X` be a scheme and `L` an invertible `𝒪_X`-module, and let
`Γ_*(X, L) = ⨁_{n ≥ 0} Γ(X, L ^⊗ n)` be the graded section ring of Stacks Tag 01CV in the
spelling `DCAG.GradedSections.sectionRing`, whose degree-`n` piece is
`DCAG.GradedSections.powSections L n` and whose internal grading is
`DCAG.AmpleFiniteAvoidance.grading`. A homogeneous element of degree `d` is
`DirectSum.of (powSections L) d a`, and it has two opens attached to it:

* `DCAG.AmpleFiniteAvoidance.nvOpen L a`, the nonvanishing open `X_a ⊆ X`;
* `AlgebraicGeometry.Proj.basicOpen (grading L) (DirectSum.of _ d a)`, the chart
  `D₊(a) ⊆ Proj Γ_*(X, L)`.

Clause (1) of Stacks Tag 01PZ is the identity `f ⁻¹ᵁ D₊(a) = X_a` for the canonical morphism
`f : X ⟶ Proj Γ_*(X, L)`. This file shows that the two sides have the same multiplicative
calculus, so that the identity, once checked on a family of homogeneous elements, holds on the
multiplicative set they generate.

## Main results

* `DCAG.SectionRingProjOverlap.of_pow_eq_of_powSec`: the `k`-th power of `DirectSum.of _ d a`
  in `Γ_*(X, L)` is `DirectSum.of _ (d * k) (powSec L a k)`.
  `DCAG.SectionRingProjOverlap.apply_of_pow` is the same read as the homogeneous component.

## References

* [Stacks Project, Tag 01PZ](https://stacks.math.columbia.edu/tag/01PZ)
* [Stacks Project, Tag 01Q1](https://stacks.math.columbia.edu/tag/01Q1)
* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)

## What is not done

The morphism `f : X ⟶ Proj Γ_*(X, L)` is not constructed here, so clause (1) of Stacks Tag 01PZ is
not proved; what is proved is that the identity it asserts propagates along the multiplication of
the section ring. Nothing is said about degree zero: `D₊(1) = ⊤` is Mathlib's
`Proj.basicOpen_one`, and the matching `X_1 = X` is not proved here.

No `@[stacks]` attribute is attached. These are overlap identities used for Tags 01PZ and 01Q1,
not the statement of either.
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

/-! ### The power of a homogeneous element, computed in the section ring -/

/-- **The `k`-th power of a homogeneous element of `Γ_*(X, L)`.** The ring power of
`DirectSum.of _ d a` is the `DirectSum.of` of `DCAG.SectionExtension.powSec`, in degree
`d * k`. -/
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
      rw [pow_succ, ih, hmul, powSec_succ]
      rfl

end DCAG.SectionRingProjOverlap

end
