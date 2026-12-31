/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SectionExtensionNoAmple/Pullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmplePullback.Basic
public import SchemeTheory.PropertiesOfSchemes.SectionExtensionNoAmple.Cover

/-!
# Nonvanishing sections of the pullback of an ample module

## Main results

* `DCAG.SectionExtensionNoAmple.hasPointwiseNonvanishing_pullbackModule_of_isAmple`: if `M` is
  ample, then every point lies in the nonvanishing locus of a section of a positive power of
  `f^* M`.

## References

* [Stacks Project, Tag 01PW](https://stacks.math.columbia.edu/tag/01PW)
* [Stacks Project, Tag 0892](https://stacks.math.columbia.edu/tag/0892)
* [Stacks Project, Tag 0H78](https://stacks.math.columbia.edu/tag/0H78)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open DCAG.Ample DCAG.AmpleTheory DCAG.NonvanishingOpen
open DCAG.AmpleFiniteAvoidance

universe u

namespace DCAG.SectionExtensionNoAmple

section Bridge

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X : Scheme.{u}} (L : X.Modules) [IsInvertibleModule X L]

/-- If every point lies in the nonvanishing open of a section of some `tensorPowModule X L m` with
`m ≥ 1`, then every point lies in that of a homogeneous element of positive degree of the section
ring. -/
theorem hasPointwiseNonvanishing_of_forall_mem_powNonvanishingOpen
    (h : ∀ x : X, ∃ m : ℕ, 1 ≤ m ∧ ∃ t : Γ(tensorPowModule X L (m : ℤ), ⊤),
      x ∈ powNonvanishingOpen X L m t) :
    HasPointwiseNonvanishing L := by
  intro x
  obtain ⟨m, hm, t, hxt⟩ := h x
  obtain ⟨b, hb⟩ := exists_powSections_nvLocus_eq L m t
  refine ⟨m, b, hm, ?_⟩
  have : (x : X) ∈ nvLocus L b := by
    rw [hb]; exact hxt
  rwa [← coe_nvOpen] at this

end Bridge

section Pullback

attribute [local instance] DCAG.SheafOfModules.monoidalCategoryPresheafOfModules
  DCAG.SheafOfModules.symmetricCategoryPresheafOfModules
  DCAG.SheafInternalHom.isMonoidal_localIso
  DCAG.SheafInternalHom.isLocalization_sheafify DCAG.SheafInternalHom.monoidalCategory
  DCAG.SheafInternalHom.sheafifyMonoidal DCAG.SheafInternalHom.braidedCategory
  DCAG.SheafInternalHom.schemeMonoidalCategory
  DCAG.SectionRingGeometric.schemeBraidedCategory
  DCAG.SectionRingGeometric.schemePreadditive
  DCAG.SectionRingGeometric.schemeTensorRightAdditive

variable {X S : Scheme.{u}} (f : X ⟶ S) (M : S.Modules) [IsInvertibleModule S M]

/-- Let `M` be an ample module on `S` and `f : X ⟶ S` a morphism. Every point of `X` lies in the
nonvanishing locus of a section of a positive power of `f^* M`. -/
theorem hasPointwiseNonvanishing_pullbackModule_of_isAmple (hM : IsAmple S M) :
    HasPointwiseNonvanishing (DCAG.AmpleLocallyClosed.pullbackModule f M) := by
  refine hasPointwiseNonvanishing_of_forall_mem_powNonvanishingOpen _ fun x ↦ ?_
  obtain ⟨m, hm, t, -, hfx⟩ := IsAmple.exists_affine_nonvanishingOpen S M hM (f.base x)
  refine ⟨m, hm, DCAG.NonvanishingPullback.pullbackPowSection f M m t, ?_⟩
  rw [DCAG.AmplePullback.powNonvanishingOpen_pullbackPowSection f M m t]
  exact hfx

end Pullback

end DCAG.SectionExtensionNoAmple
