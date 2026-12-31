/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Twist/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.Descent

/-!
# The basic opens of an affine open contained in a smaller one

A `DCAG.RelativeProj.Situation` is a scheme `S` with a quasi-coherent commutative graded algebra
`𝒜`. Let `W ≤ W'` be affine opens of `S`.  The basic opens `D(g)` of `W'` contained in `W` cover
`W`, and `Proj 𝒜(W)` is covered by the images of `Proj 𝒜(D(g))`.

## Main results

* `DCAG.RelativeProj.Situation.isAwayDegreewise_restrictOfBase`: the map `𝒜(W) → 𝒜(D(g))` is a
  degreewise localization.
* `DCAG.RelativeProj.Situation.exists_chart_point`: every point of `Proj 𝒜(W)` is the image of a
  point of `Proj 𝒜(D(g))` for some `g`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.GradedLocalization

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- If `W` is a basic open `D(g)` of `W'`, then `𝒜(W') → 𝒜(W)` is a degreewise localization at `g`.
-/
theorem isAwayDegreewise_of_eq_basicOpen {W W' : s.base.Opens} (hW' : IsAffineOpen W')
    (g : Γ(s.base, W')) (hWeq : W = s.base.basicOpen g) (hle : W ≤ W') :
    IsAwayDegreewise (gradedSectionRestriction s W W' hle) (s.sectionRingBaseMap W' g) := by
  subst hWeq
  exact isAwayDegreewise_basicOpen s g hW'

/-- The form of `gradedSectionRestriction_baseMap` for functions in `Γ(S, V)`. -/
theorem gradedSectionRestriction_sectionRingBaseMap {U V : s.base.Opens} (h : U ≤ V)
    (r : Γ(s.base, V)) :
    (gradedSectionRestriction s U V h) (s.sectionRingBaseMap V r) =
      s.sectionRingBaseMap U (s.base.presheaf.map (homOfLE h).op r) :=
  gradedSectionRestriction_baseMap s U V h r

/-- For a basic open `D(g)` of `W'` contained in `W`, the map `𝒜(W) → 𝒜(D(g))` is a degreewise
localization at the image of `g`. -/
theorem isAwayDegreewise_restrictOfBase {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (g : Γ(s.base, W')) (hgle : s.base.basicOpen g ≤ W) :
    IsAwayDegreewise (gradedSectionRestriction s (s.base.basicOpen g) W hgle)
      ((gradedSectionRestriction s W W' h) (s.sectionRingBaseMap W' g)) := by
  rw [gradedSectionRestriction_sectionRingBaseMap s h g]
  refine isAwayDegreewise_of_eq_basicOpen s hW (s.base.presheaf.map (homOfLE h).op g) ?_ hgle
  rw [Scheme.basicOpen_res, inf_eq_right.mpr hgle]

/-- On points, `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is the map of homogeneous prime ideals given by restriction.
-/
theorem base_projInclusionMap (U V : s.base.Opens) (hUV : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (z : ProjectiveSpectrum (s.sectionRingGrading U)) :
    (projInclusionMap s U V hUV hU hV).base z =
      ProjectiveSpectrum.comapFun (gradedSectionRestriction s U V hUV)
        (irrelevant_le_map_gradedSectionRestriction s U V hUV hU hV) z := rfl

/-- A point of `Proj 𝒜(W)` and its image in `Proj 𝒜(W')` lie over the same point of the base. -/
theorem chartToBase_projInclusion {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (z : ↥(AlgebraicGeometry.Proj (s.sectionRingGrading W))) :
    chartToBase s W' hW' (projInclusionMap s W W' h hW hW' z) = chartToBase s W hW z := by
  rw [← Scheme.Hom.comp_apply, projInclusionMap_comp_chartToBase]

/-- The open `D₊(g)` of `Proj 𝒜(W')`, for a function `g` on `W'`, is the inverse image of `D(g)`. -/
theorem basicOpen_eq_chartToBase_preimage {W' : s.base.Opens} (hW' : IsAffineOpen W')
    (g : Γ(s.base, W')) :
    AlgebraicGeometry.Proj.basicOpen (s.sectionRingGrading W') (s.sectionRingBaseMap W' g) =
      chartToBase s W' hW' ⁻¹ᵁ s.base.basicOpen g := by
  rw [← projInclusionToOpen_preimage s g hW',
    projInclusionToOpen_preimage_opensRange s (s.base.basicOpen g) W'
      (s.base.basicOpen_le g) hW']

/-- Every point of `Proj 𝒜(W)` lies over a basic open of `W'` contained in `W`. -/
theorem exists_basicOpen_le_chartToBase {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (y : ProjectiveSpectrum (s.sectionRingGrading W)) :
    ∃ (g : Γ(s.base, W')) (_ : s.base.basicOpen g ≤ W),
      chartToBase s W hW y ∈ s.base.basicOpen g := by
  have hyW : chartToBase s W hW y ∈ W := chartToBase_mem s W hW y
  obtain ⟨g, hgle, hgy⟩ := hW'.exists_basicOpen_le (⟨chartToBase s W hW y, hyW⟩ : W) (h hyW)
  exact ⟨g, hgle, hgy⟩

/-- Every point of `Proj 𝒜(W)` is the image of a point of `Proj 𝒜(D(g))` for a basic open `D(g)` of
`W'` contained in `W`. -/
theorem exists_chart_point {W W' : s.base.Opens} (h : W ≤ W') (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (y : ProjectiveSpectrum (s.sectionRingGrading W)) :
    ∃ (g : Γ(s.base, W')) (hg : s.base.basicOpen g ≤ W)
      (z : ProjectiveSpectrum (s.sectionRingGrading (s.base.basicOpen g))),
      ProjectiveSpectrum.comapFun (gradedSectionRestriction s (s.base.basicOpen g) W hg)
        (irrelevant_le_map_gradedSectionRestriction s (s.base.basicOpen g) W hg
          (hW'.basicOpen g) hW) z = y := by
  obtain ⟨g, hgle, hgy⟩ := exists_basicOpen_le_chartToBase s h hW hW' y
  have hoi := isOpenImmersion_projInclusionMap s hgle (hW'.basicOpen g) hW
  have hrange := opensRange_projInclusionMap s hgle (hW'.basicOpen g) hW
  have hy : y ∈
      (projInclusionMap s (s.base.basicOpen g) W hgle (hW'.basicOpen g) hW).opensRange := by
    rw [hrange]
    exact hgy
  obtain ⟨z, hz⟩ := hy
  exact ⟨g, hgle, z, hz⟩

end DCAG.RelativeProj.Situation
