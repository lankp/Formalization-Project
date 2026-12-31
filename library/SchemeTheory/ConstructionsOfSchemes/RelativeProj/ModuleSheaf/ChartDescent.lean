/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/ModuleSheaf/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.BasicOpenCover
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Bijective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.ModuleSheaf.Local

/-!
# Descent along basic opens for the sheaves of graded modules

A `DCAG.RelativeProj.Situation` is a scheme `S` with a quasi-coherent commutative graded algebra
`𝒜`. For an open `U` of `S`, write `𝒜(U)` for its graded ring of sections.  Let `ℳ(U)` be graded
`𝒜(U)`-modules with compatible restriction maps that preserve degrees.  Assume that `ℳ(V) → ℳ(D(g))`
is a degreewise localization for every basic open `D(g)` of an affine open `V`.  Then for affine
opens `W ≤ W'` the sheaf of `ℳ(W')` on `Proj 𝒜(W')` restricts to the sheaf of `ℳ(W)` on `Proj 𝒜(W)`.

## Main results

* `DCAG.RelativeProj.Situation.bijective_fibreMap_of_basicOpen`: the statement at a point.
* `DCAG.RelativeProj.Situation.bijective_sectionsMap_of_basicOpen`: the statement on sections.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01M6](https://stacks.math.columbia.edu/tag/01M6)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite HomogeneousIdeal
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.ProjModuleComparison DCAG.GradedLocalization
open scoped DCAG.GradedLocalization

universe u

attribute [local instance_reducible] ProjectiveSpectrum.top

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u}) {M μ : s.base.Opens → Type u}
  [∀ U, AddCommGroup (M U)] [∀ U, Module (s.sectionRing U) (M U)]
  [∀ U, SetLike (μ U) (M U)] [∀ U, AddSubgroupClass (μ U) (M U)]
  (ℳ : ∀ U, ℤ → μ U) [∀ U, DirectSum.Decomposition (ℳ U)]
  [∀ U, SetLike.GradedSMul (s.sectionRingGrading U) (ℳ U)]
  (res : ∀ {U V : s.base.Opens} (h : U ≤ V),
    M V →ₛₗ[(gradedSectionRestriction s U V h).toRingHom] M U)
  (hres : ∀ {U V W : s.base.Opens} (hUV : U ≤ V) (hVW : V ≤ W) (z : M W),
    res (hUV.trans hVW) z = res hUV (res hVW z))
  (hloc : ∀ {V : s.base.Opens} (_ : IsAffineOpen V) (g : Γ(s.base, V)),
    IsAwayDegreewiseModule
      (gradedSectionRestriction s (s.base.basicOpen g) V (s.base.basicOpen_le g))
      (ℳ V) (ℳ (s.base.basicOpen g)) (res (s.base.basicOpen_le g)) (s.sectionRingBaseMap V g))
  (hmem : ∀ {U V : s.base.Opens} (h : U ≤ V) (i : ℤ) {z : M V}, z ∈ ℳ V i → res h z ∈ ℳ U i)

omit [∀ U, DirectSum.Decomposition (ℳ U)]
  [∀ U, SetLike.GradedSMul (s.sectionRingGrading U) (ℳ U)]
  [∀ U, AddSubgroupClass (μ U) (M U)] in
include hloc in
/-- If `W` is a basic open `D(g)` of `W'`, then `ℳ(W') → ℳ(W)` is a degreewise localization at `g`.
-/
private theorem isAwayDegreewiseModule_of_eq_basicOpen {W W' : s.base.Opens}
    (hW' : IsAffineOpen W') (g : Γ(s.base, W')) (hWeq : W = s.base.basicOpen g) (hle : W ≤ W') :
    IsAwayDegreewiseModule (gradedSectionRestriction s W W' hle)
      (ℳ W') (ℳ W)
      (res hle) (s.sectionRingBaseMap W' g) := by
  subst hWeq
  exact hloc hW' g

omit [∀ U, DirectSum.Decomposition (ℳ U)]
  [∀ U, SetLike.GradedSMul (s.sectionRingGrading U) (ℳ U)]
  [∀ U, AddSubgroupClass (μ U) (M U)] in
include hloc in
/-- For a basic open `D(g)` of `W'` contained in `W`, the map `ℳ(W) → ℳ(D(g))` is a degreewise
localization at the image of `g`. -/
private theorem isAwayDegreewiseModule_restrictOfBase {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (g : Γ(s.base, W')) (hgle : s.base.basicOpen g ≤ W) :
    IsAwayDegreewiseModule (gradedSectionRestriction s (s.base.basicOpen g) W hgle)
      (ℳ W) (ℳ (s.base.basicOpen g))
      (res hgle)
      ((gradedSectionRestriction s W W' h) (s.sectionRingBaseMap W' g)) := by
  rw [gradedSectionRestriction_sectionRingBaseMap s h g]
  refine isAwayDegreewiseModule_of_eq_basicOpen s ℳ res hloc hW
    (s.base.presheaf.map (homOfLE h).op g) ?_ hgle
  rw [Scheme.basicOpen_res, inf_eq_right.mpr hgle]

omit [∀ U, SetLike.GradedSMul (s.sectionRingGrading U) (ℳ U)] in
include hres hloc in
/-- For affine opens `W ≤ W'`, the map `ℳ(W') → ℳ(W)` induces bijections of the localizations at the
points of `Proj 𝒜(W)`. -/
theorem bijective_fibreMap_of_basicOpen {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (y : ProjectiveSpectrum (s.sectionRingGrading W)) :
    Function.Bijective (fibreMap (gradedSectionRestriction s W W' h)
      (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW')
      (res h) y) := by
  obtain ⟨g, hgle, z, hz⟩ := exists_chart_point s h hW hW' y
  subst hz
  refine bijective_fibreMap_of_eq_comp _
    (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW') _
    _ (irrelevant_le_map_gradedSectionRestriction s (s.base.basicOpen g) W hgle
      (hW'.basicOpen g) hW) _
    (irrelevant_le_map_gradedSectionRestriction s (s.base.basicOpen g) W' (hgle.trans h)
      (hW'.basicOpen g) hW')
    (gradedSectionRestriction_comp s (s.base.basicOpen g) W W' hgle h)
    _ (hres hgle h) z ?_ ?_
  · exact bijective_fibreMap _ _ _ (isAwayDegreewise_basicOpen s g hW')
      (hloc hW' g) z
  · exact injective_localizedModuleMap _ _ _ _ (isAwayDegreewise_restrictOfBase s h hW g hgle)
      (isAwayDegreewiseModule_restrictOfBase s ℳ res hloc h hW g hgle) rfl

include hres hloc in
/-- For a basic open `D(g)` of `W'` contained in `W`, the map of sections given by `ℳ(W') → ℳ(W)` is
surjective over every open of `Proj 𝒜(W')` contained in `D₊(g)`. -/
private theorem surjective_sectionsMap_of_basicOpen {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (g : Γ(s.base, W'))
    (hgle : s.base.basicOpen g ≤ W)
    (V : Opens (ProjectiveSpectrum.top (s.sectionRingGrading W')))
    (hV : V ≤ AlgebraicGeometry.Proj.basicOpen (s.sectionRingGrading W')
      (s.sectionRingBaseMap W' g)) :
    Function.Surjective (sectionsMap (gradedSectionRestriction s W W' h)
      (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW')
      (res h) (hmem h) V) := by
  have hx : ∀ x : V, s.sectionRingBaseMap W' g ∉ x.1.asHomogeneousIdeal := fun x ↦
    (AlgebraicGeometry.Proj.mem_basicOpen (s.sectionRingGrading W')
      (s.sectionRingBaseMap W' g) x.1).mp (hV x.2)
  refine surjective_sectionsMap_of_eq_comp _
    (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW') _
    (hmem h) _
    (irrelevant_le_map_gradedSectionRestriction s (s.base.basicOpen g) W hgle
      (hW'.basicOpen g) hW)
    _ (hmem hgle)
    (irrelevant_le_map_gradedSectionRestriction s (s.base.basicOpen g) W' (hgle.trans h)
      (hW'.basicOpen g) hW')
    (gradedSectionRestriction_comp s (s.base.basicOpen g) W W' hgle h) _
    (hmem (hgle.trans h))
    (hres hgle h) V ?_ ?_
  · exact (bijective_sectionsMap _ _ _ _ (isAwayDegreewise_basicOpen s g hW')
      (sectionRingBaseMap_mem_zero s W' g)
      (hloc hW' g) V hx).2
  · exact injective_sectionsMap _ _ _ _ (isAwayDegreewise_restrictOfBase s h hW g hgle)
      ((gradedSectionRestriction s W W' h).map_mem (sectionRingBaseMap_mem_zero s W' g))
      (isAwayDegreewiseModule_restrictOfBase s ℳ res hloc h hW g hgle) _ fun x ↦ hx ⟨_, x.2⟩

include hres hloc in
/-- For affine opens `W ≤ W'`, the map of sections given by `ℳ(W') → ℳ(W)` is bijective over every
open of `Proj 𝒜(W')` contained in the image of `Proj 𝒜(W)`. -/
theorem bijective_sectionsMap_of_basicOpen {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W')
    (U : Opens (ProjectiveSpectrum.top (s.sectionRingGrading W')))
    (hU : ∀ x : U, ∃ y : ProjectiveSpectrum (s.sectionRingGrading W),
      ProjectiveSpectrum.comapFun (gradedSectionRestriction s W W' h)
        (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW') y = x.1) :
    Function.Bijective (sectionsMap (gradedSectionRestriction s W W' h)
      (irrelevant_le_map_gradedSectionRestriction s W W' h hW hW')
      (res h) (hmem h) U) := by
  refine bijective_sectionsMap_of_cover _ _ _ _ U
    (ι := {g : Γ(s.base, W') // s.base.basicOpen g ≤ W})
    (fun g ↦ AlgebraicGeometry.Proj.basicOpen (s.sectionRingGrading W')
      (s.sectionRingBaseMap W' g.1) ⊓ U)
    (fun _ ↦ inf_le_right) (fun x ↦ ?_) hU
    (fun y ↦ (bijective_fibreMap_of_basicOpen s ℳ res hres hloc h hW hW' y).1)
    (fun g ↦ surjective_sectionsMap_of_basicOpen s ℳ res hres hloc hmem h hW hW' g.1 g.2 _
      inf_le_left)
  obtain ⟨y, hy⟩ := hU x
  obtain ⟨g, hgle, hgy⟩ := exists_basicOpen_le_chartToBase s h hW hW' y
  refine ⟨⟨g, hgle⟩, ?_, x.2⟩
  rw [basicOpen_eq_chartToBase_preimage s hW' g]
  change chartToBase s W' hW' x.1 ∈ s.base.basicOpen g
  rw [← hy, ← base_projInclusionMap s W W' h hW hW' y, chartToBase_projInclusion s h hW hW' y]
  exact hgy

end DCAG.RelativeProj.Situation
