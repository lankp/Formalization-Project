/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleImmersionReduction/Generation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.SectionExtension.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveFromSections.Ratio

/-!
# A generating family of global sections of one tensor power, from ampleness

A finite family of global sections of an invertible module generates it if and only if the
nonvanishing opens of the family cover the scheme. On an ample module some power has such a family.

## Main results

* `DCAG.AmpleImmersionReduction.generatesStalks_of_forall_exists_mem`,
  `DCAG.AmpleImmersionReduction.generatesStalks_iff_forall_exists_mem`: generation is the
  nonvanishing cover.

## References

* [Stacks Project, Tag 01NE](https://stacks.math.columbia.edu/tag/01NE)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01PS](https://stacks.math.columbia.edu/tag/01PS)
* [Stacks Project, Tag 01Q3](https://stacks.math.columbia.edu/tag/01Q3)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample DCAG.ProjectiveFromSections

universe u

namespace DCAG.AmpleImmersionReduction

/-! ### Generation is the nonvanishing cover -/

section Generation

variable {X : Scheme.{u}} {L : X.Modules} [DCAG.Ample.IsInvertibleModule X L]

/-- A family of global sections of an invertible module generates every stalk if its nonvanishing
opens cover `X`. -/
theorem generatesStalks_of_forall_exists_mem {ι : Type*} (s : ι → Γ(L, ⊤))
    (h : ∀ x : X, ∃ i, x ∈ nvCover s i) : GeneratesStalks s := by
  classical
  intro x w
  obtain ⟨i, hi⟩ := h x
  obtain ⟨r, hr⟩ := DCAG.SectionProduct.exists_smul_Γgerm L (s i)
    ((DCAG.NonvanishingOpen.mem_nonvanishingOpen X L (s i) x).mp hi) w
  refine ⟨{i}, fun j ↦ if j = i then r else 0, ?_⟩
  simpa using hr

end Generation

end DCAG.AmpleImmersionReduction
