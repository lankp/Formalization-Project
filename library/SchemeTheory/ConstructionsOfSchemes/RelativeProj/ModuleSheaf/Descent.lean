/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.BasicOpen
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.ChartDescent

/-!
# The sheaves of a graded module on the charts of the relative `Proj`

A `DCAG.RelativeProj.Situation` is a scheme `S` with a quasi-coherent commutative graded
algebra `𝒜`.  For an open `U` of `S`, write `𝒜(U)` for its graded ring of sections.  For a graded
module `ℳ` over `𝒜`, write `ℳ(U)` for the graded `𝒜(U)`-module of its sections.  Let the pieces of
`ℳ` be quasi-coherent and `W ≤ W'` affine opens.  Then the sheaf of `ℳ(W')` on `Proj 𝒜(W')`
restricts to the sheaf of `ℳ(W)` on `Proj 𝒜(W)`: the map of sections is bijective over every open in
the image of `Proj 𝒜(W)`.  This is
`DCAG.RelativeProj.Situation.bijective_sectionsMap_of_basicOpen` for the modules `ℳ(U)`.

## Main results

* `DCAG.RelativeProj.Situation.bijective_fibreMap_sectionModuleRestrict`: the statement at a point.
* `DCAG.RelativeProj.Situation.bijective_sectionsMap_sectionModuleRestrict`: the statement on
  sections.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
* [Stacks Project, Tag 01O7](https://stacks.math.columbia.edu/tag/01O7)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjModuleComparison DCAG.GradedLocalization
open scoped DCAG.GradedLocalization

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top
attribute [local instance] DCAG.RelativeProj.Situation.sectionModuleDecomposition

namespace DCAG.RelativeProj.Situation

variable {s : Situation.{u}} (ℳ : SheafOfModules.LeftGradedModule.{u, u, u, u, u} s.algebra)

/-- The restriction map `ℳ(V) → ℳ(U)` preserves degrees. -/
theorem sectionModuleRestrictₛₗ_mem_grading {U V : s.base.Opens} (h : U ≤ V) (i : ℤ)
    {z : sectionModule ℳ V} (hz : z ∈ sectionModuleGrading ℳ V i) :
    sectionModuleRestrictₛₗ ℳ h z ∈ sectionModuleGrading ℳ U i :=
  sectionModuleRestrict_mem_grading ℳ h hz

/-- Restriction from `W` to `U` is restriction to `V` followed by restriction to `U`. -/
theorem sectionModuleRestrictₛₗ_trans {U V W : s.base.Opens} (hUV : U ≤ V) (hVW : V ≤ W)
    (z : sectionModule ℳ W) :
    sectionModuleRestrictₛₗ ℳ (hUV.trans hVW) z
      = sectionModuleRestrictₛₗ ℳ hUV (sectionModuleRestrictₛₗ ℳ hVW z) := by
  rw [sectionModuleRestrictₛₗ_apply, sectionModuleRestrictₛₗ_apply,
    sectionModuleRestrictₛₗ_apply, sectionModuleRestrict_comp ℳ hUV hVW]
  rfl

variable [∀ n : ℤ, (ℳ.piece n).IsQuasicoherent]

/-- For affine opens `W ≤ W'`, the map `ℳ(W') → ℳ(W)` induces bijections of the localizations at the
points of `Proj 𝒜(W)`. -/
theorem bijective_fibreMap_sectionModuleRestrict {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (y : ProjectiveSpectrum (s.sectionRingGrading W)) :
    Function.Bijective (fibreMap (gradedSectionRestriction s W W' h)
      (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW')
      (sectionModuleRestrictₛₗ ℳ h) y) :=
  bijective_fibreMap_of_basicOpen s (sectionModuleGrading ℳ) (sectionModuleRestrictₛₗ ℳ)
    (sectionModuleRestrictₛₗ_trans ℳ) (fun hV g ↦ isAwayDegreewiseModule_basicOpen ℳ g hV)
      h hW hW' y

/-- For affine opens `W ≤ W'`, the map of sections given by `ℳ(W') → ℳ(W)` is bijective over every
open of `Proj 𝒜(W')` contained in the image of `Proj 𝒜(W)`. -/
theorem bijective_sectionsMap_sectionModuleRestrict {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (U : Opens (ProjectiveSpectrum.top (s.sectionRingGrading W')))
    (hU : ∀ x : U, ∃ y : ProjectiveSpectrum (s.sectionRingGrading W),
      ProjectiveSpectrum.comapFun (gradedSectionRestriction s W W' h)
        (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW') y = x.1) :
    Function.Bijective (sectionsMap (gradedSectionRestriction s W W' h)
      (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW')
      (sectionModuleRestrictₛₗ ℳ h) (sectionModuleRestrictₛₗ_mem_grading ℳ h) U) :=
  bijective_sectionsMap_of_basicOpen s (sectionModuleGrading ℳ) (sectionModuleRestrictₛₗ ℳ)
    (sectionModuleRestrictₛₗ_trans ℳ) (fun hV g ↦ isAwayDegreewiseModule_basicOpen ℳ g hV)
    (sectionModuleRestrictₛₗ_mem_grading ℳ) h hW hW' U hU

end DCAG.RelativeProj.Situation
