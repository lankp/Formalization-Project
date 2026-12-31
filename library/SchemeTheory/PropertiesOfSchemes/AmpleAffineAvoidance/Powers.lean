/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleAffineAvoidance/Powers.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Preliminaries.Categories.Monoidal.TensorPow
public import SchemeTheory.PropertiesOfSchemes.AmpleFiniteAvoidance.Basic

/-!
# Powers of homogeneous sections

A power of a homogeneous element of the section ring has the same nonvanishing locus. So two
homogeneous elements of positive degree can be replaced by elements of one degree.

## Main results

* `DCAG.AmpleAffineAvoidance.exists_pow_of_dvd`: an element of degree `n` has the nonvanishing locus
  of an element of degree `m`, for every positive multiple `m` of `n`.
* `DCAG.AmpleAffineAvoidance.exists_common_degree`: the second statement above.

## References

* [Stacks Project, Tag 01CV](https://stacks.math.columbia.edu/tag/01CV)
* [Stacks Project, Tag 01ZY](https://stacks.math.columbia.edu/tag/01ZY)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite
open CategoryTheory.MonoidalCategory (tensorPow)
open DCAG.Ample DCAG.GradedSections DCAG.SectionProduct DCAG.AmpleFiniteAvoidance

universe u

namespace DCAG.AmpleAffineAvoidance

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

omit [IsInvertibleModule X L] in
/-- The nonvanishing locus of a homogeneous element does not change under an equality of degrees. -/
theorem nvLocus_comp_eqToHom {n m : ℕ} (h : n = m) (s : powSections L n) :
    nvLocus L (s ≫ eqToHom (congrArg (tensorPow L) h)) = nvLocus L s := by
  rw [nvLocus, globalSection_comp]
  exact nonvanishingLocus_congr
    (eqToIso (congrArg (tensorPow L) h)) _

/-- An element `s` of degree `n` has the nonvanishing locus of an element of degree `n * (k + 1)`.
-/
theorem exists_pow_succ {n : ℕ} (s : powSections L n) (k : ℕ) :
    ∃ t : powSections L (n * (k + 1)), nvLocus L t = nvLocus L s := by
  induction k with
  | zero =>
      have h : n = n * (0 + 1) := by lia
      exact ⟨s ≫ eqToHom (congrArg (tensorPow L) h),
        nvLocus_comp_eqToHom L h s⟩
  | succ k ih =>
      obtain ⟨t, ht⟩ := ih
      refine ⟨DCAG.GradedSections.mul t s, ?_⟩
      rw [nvLocus_mul, ht, Set.inter_self]

/-- An element of degree `n` has the nonvanishing locus of an element of degree `m`, for every
positive multiple `m` of `n`. -/
theorem exists_pow_of_dvd {n m : ℕ} (s : powSections L n) (h : n ∣ m) (hm : 1 ≤ m) :
    ∃ t : powSections L m, nvLocus L t = nvLocus L s := by
  obtain ⟨k, rfl⟩ := h
  match k with
  | 0 => simp at hm
  | j + 1 => exact exists_pow_succ L s j

/-- Two homogeneous elements of positive degrees have the nonvanishing loci of two elements of one
positive degree. -/
theorem exists_common_degree {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n)
    (a : powSections L d) (b : powSections L n) :
    ∃ (m : ℕ) (a' b' : powSections L m), 1 ≤ m ∧ nvLocus L a' = nvLocus L a ∧
      nvLocus L b' = nvLocus L b := by
  have hm : 1 ≤ d * n := Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by lia) (by lia))
  obtain ⟨a', ha'⟩ := exists_pow_of_dvd L a (Dvd.intro n rfl) hm
  obtain ⟨b', hb'⟩ := exists_pow_of_dvd L b (Dvd.intro_left d rfl) hm
  exact ⟨d * n, a', b', hm, ha', hb'⟩

end DCAG.AmpleAffineAvoidance
