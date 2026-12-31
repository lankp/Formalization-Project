/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/Charts/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.Charts.BasicOpen

/-!
# The relative `Proj` of a situation

A `DCAG.RelativeProj.Situation` is a scheme `S` with a quasi-coherent commutative graded
algebra `𝒜`.  For an open `U` of `S`, write `𝒜(U)` for its graded ring of sections.  For affine
opens `W ≤ W'`, the morphism `Proj 𝒜(W) ⟶ Proj 𝒜(W')` is an open immersion onto the inverse image of
`W`.  The case of a basic open is
`DCAG.RelativeProj.Situation.isOpenImmersion_projInclusionMap_basicOpen`, and the basic opens of
`W'` contained in `W` cover `W`.  So the charts glue to a scheme over `S`.

## Main definitions

* `DCAG.RelativeProj.Situation.chartToBase`: the morphism `Proj 𝒜(U) ⟶ S`.
* `DCAG.RelativeProj.Situation.chartData`: the glueing data.
* `DCAG.RelativeProj.Situation.relativeProj`, `DCAG.RelativeProj.Situation.relativeProjToBase` and
  `DCAG.RelativeProj.Situation.relativeProjChart`: the relative `Proj`, its morphism to `S` and its
  charts.

## Main results

* `DCAG.RelativeProj.Situation.isOpenImmersion_projInclusionMap` and
  `DCAG.RelativeProj.Situation.opensRange_projInclusionMap`: the morphisms of charts.
* `DCAG.RelativeProj.Situation.relativeProjChart_isPullback`: the chart over `W` is the inverse
  image of `W`.

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite
open HomogeneousLocalization HomogeneousIdeal

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- The morphism `Proj 𝒜(U) ⟶ Proj 𝒜(W)` is the composite through `Proj 𝒜(V)`, for `U ≤ V ≤ W`. -/
theorem projInclusionMap_comp (U V W : s.base.Opens) (hUV : U ≤ V) (hVW : V ≤ W)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W) :
    projInclusionMap s U W (hUV.trans hVW) hU hW =
      projInclusionMap s U V hUV hU hV ≫ projInclusionMap s V W hVW hV hW := by
  rw [projInclusionMap, projInclusionMap, projInclusionMap, ← Proj.map_comp]
  exact Proj.map_congr (gradedSectionRestriction_comp s U V W hUV hVW) _ _

/-- The morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is compatible with the inclusion of `U` in `V`. -/
theorem projInclusionMap_comp_projInclusionToOpen (U V : s.base.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    projInclusionMap s U V h hU hV ≫ projInclusionToOpen s V hV =
      projInclusionToOpen s U hU ≫ s.base.homOfLE h := by
  rw [projInclusionToOpen, projInclusionToOpen, projInclusionMap, Proj.map_toSpecZero_assoc,
    Category.assoc, Category.assoc,
    DCAG.RelativeProj.isoSpec_inv_homOfLE hU hV h, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc]
  exact congrArg
    (fun k ↦ Proj.toSpecZero (s.sectionRingGrading U) ≫ Spec.map k ≫ hV.isoSpec.inv)
    (sectionRingZeroMap_restrict s U V h).symm

/-- The morphism `Proj 𝒜(U) ⟶ S`. -/
noncomputable def chartToBase (U : s.base.Opens) (hU : IsAffineOpen U) :
    Proj (s.sectionRingGrading U) ⟶ s.base :=
  projInclusionToOpen s U hU ≫ U.ι

/-- The morphism `Proj 𝒜(U) ⟶ Proj 𝒜(V)` is one over `S`. -/
theorem projInclusionMap_comp_chartToBase (U V : s.base.Opens) (h : U ≤ V)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) :
    projInclusionMap s U V h hU hV ≫ chartToBase s V hV = chartToBase s U hU := by
  rw [chartToBase, chartToBase, ← Category.assoc, projInclusionMap_comp_projInclusionToOpen,
    Category.assoc, Scheme.homOfLE_ι]

/-- The image of `Proj 𝒜(U)` in `S` is contained in `U`. -/
theorem chartToBase_mem (U : s.base.Opens) (hU : IsAffineOpen U)
    (x : Proj (s.sectionRingGrading U)) : chartToBase s U hU x ∈ U := by
  have hmem : chartToBase s U hU x ∈ U.ι.opensRange :=
    ⟨projInclusionToOpen s U hU x, (Scheme.Hom.comp_apply _ _ x).symm⟩
  rwa [U.opensRange_ι] at hmem

/-- The inverse image of `U ≤ V` in `Proj 𝒜(V)`, by the morphism to `V` and by that to `S`. -/
theorem projInclusionToOpen_preimage_opensRange (U V : s.base.Opens) (h : U ≤ V)
    (hV : IsAffineOpen V) :
    projInclusionToOpen s V hV ⁻¹ᵁ (s.base.homOfLE h).opensRange = chartToBase s V hV ⁻¹ᵁ U := by
  rw [Scheme.opensRange_homOfLE, chartToBase, Scheme.Hom.comp_preimage]

/-- The morphism `Proj 𝒜(W) ⟶ Proj 𝒜(W')` is an open immersion if `W` is a basic open of `W'`. -/
theorem isOpenImmersion_projInclusionMap_of_eq_basicOpen {W W' : s.base.Opens}
    (hW' : IsAffineOpen W') (g : Γ(s.base, W')) (hWeq : W = s.base.basicOpen g)
    (h : W ≤ W') (hW : IsAffineOpen W) :
    IsOpenImmersion (projInclusionMap s W W' h hW hW') := by
  subst hWeq
  exact isOpenImmersion_projInclusionMap_basicOpen s g hW' hW

/-- The image of `Proj 𝒜(W) ⟶ Proj 𝒜(W')` is the inverse image of `W` if `W` is a basic open of
`W'`. -/
theorem opensRange_projInclusionMap_of_eq_basicOpen {W W' : s.base.Opens}
    (hW' : IsAffineOpen W') (g : Γ(s.base, W')) (hWeq : W = s.base.basicOpen g)
    (h : W ≤ W') (hW : IsAffineOpen W) :
    letI := isOpenImmersion_projInclusionMap_of_eq_basicOpen s hW' g hWeq h hW
    (projInclusionMap s W W' h hW hW').opensRange = chartToBase s W' hW' ⁻¹ᵁ W := by
  subst hWeq
  have := isOpenImmersion_projInclusionMap_basicOpen s g hW' hW
  rw [← projInclusionToOpen_preimage_opensRange s _ W' h hW']
  exact (opensRange_projInclusionMap_basicOpen s g hW' hW).symm

/-- A basic open of `W'` contained in `W` is a basic open of `W`. -/
private theorem basicOpen_res_eq {W W' : s.base.Opens} (h : W ≤ W') (g : Γ(s.base, W'))
    (hg : s.base.basicOpen g ≤ W) :
    s.base.basicOpen (s.base.presheaf.map (homOfLE h).op g) = s.base.basicOpen g := by
  rw [Scheme.basicOpen_res, inf_eq_right.mpr hg]

/-- Every point of `W ≤ W'` lies in a basic open of `W'` contained in `W`. -/
private theorem exists_basicOpen_le_mem {W W' : s.base.Opens} (h : W ≤ W')
    (hW' : IsAffineOpen W') {p : s.base} (hp : p ∈ W) :
    ∃ g : Γ(s.base, W'), s.base.basicOpen g ≤ W ∧ p ∈ s.base.basicOpen g := by
  obtain ⟨g, hg, hpg⟩ := hW'.exists_basicOpen_le (⟨p, hp⟩ : W) (h hp)
  exact ⟨g, hg, hpg⟩

/-- For a basic open `D(g)` of `W'` contained in `W`, the morphism `Proj 𝒜(D(g)) ⟶ Proj 𝒜(W)` is an
open immersion. -/
private theorem isOpenImmersion_smallChart {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (g : Γ(s.base, W'))
    (hg : s.base.basicOpen g ≤ W) :
    IsOpenImmersion (projInclusionMap s (s.base.basicOpen g) W hg (hW'.basicOpen g) hW) :=
  isOpenImmersion_projInclusionMap_of_eq_basicOpen s hW
    (s.base.presheaf.map (homOfLE h).op g) (basicOpen_res_eq s h g hg).symm hg (hW'.basicOpen g)

/-- The image of `Proj 𝒜(D(g)) ⟶ Proj 𝒜(W)` is the inverse image of `D(g)`. -/
private theorem opensRange_smallChart {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (g : Γ(s.base, W'))
    (hg : s.base.basicOpen g ≤ W) :
    letI := isOpenImmersion_smallChart s h hW hW' g hg
    (projInclusionMap s (s.base.basicOpen g) W hg (hW'.basicOpen g) hW).opensRange =
      chartToBase s W hW ⁻¹ᵁ s.base.basicOpen g :=
  opensRange_projInclusionMap_of_eq_basicOpen s hW
    (s.base.presheaf.map (homOfLE h).op g) (basicOpen_res_eq s h g hg).symm hg (hW'.basicOpen g)

/-- A point of `Proj 𝒜(W)` and its image in `Proj 𝒜(W')` lie over the same point of `S`. -/
private theorem chartToBase_projInclusionMap {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') (z : Proj (s.sectionRingGrading W)) :
    chartToBase s W' hW' (projInclusionMap s W W' h hW hW' z) = chartToBase s W hW z := by
  rw [← Scheme.Hom.comp_apply, projInclusionMap_comp_chartToBase]

/-- The morphism `Proj 𝒜(D(g)) ⟶ Proj 𝒜(W')` is an open immersion. -/
private theorem isOpenImmersion_bigChart {W W' : s.base.Opens} (h : W ≤ W')
    (hW' : IsAffineOpen W') (g : Γ(s.base, W')) (hg : s.base.basicOpen g ≤ W) :
    IsOpenImmersion (projInclusionMap s (s.base.basicOpen g) W' (hg.trans h)
      (hW'.basicOpen g) hW') :=
  isOpenImmersion_projInclusionMap_of_eq_basicOpen s hW' g rfl (hg.trans h) (hW'.basicOpen g)

/-- The morphism `Proj 𝒜(D(g)) ⟶ Proj 𝒜(W')` factors through `Proj 𝒜(W)`. -/
private theorem bigChart_eq {W W' : s.base.Opens} (h : W ≤ W') (hW : IsAffineOpen W)
    (hW' : IsAffineOpen W') (g : Γ(s.base, W')) (hg : s.base.basicOpen g ≤ W)
    (z : Proj (s.sectionRingGrading (s.base.basicOpen g))) :
    projInclusionMap s (s.base.basicOpen g) W' (hg.trans h) (hW'.basicOpen g) hW' z =
      projInclusionMap s W W' h hW hW'
        (projInclusionMap s (s.base.basicOpen g) W hg (hW'.basicOpen g) hW z) := by
  rw [projInclusionMap_comp s (s.base.basicOpen g) W W' hg h (hW'.basicOpen g) hW hW',
    Scheme.Hom.comp_apply]

/-- The morphism `Proj 𝒜(W) ⟶ Proj 𝒜(W')` is injective. -/
private theorem injective_projInclusionMap {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') :
    Function.Injective (projInclusionMap s W W' h hW hW').base := by
  intro x y hxy
  obtain ⟨g, hgle, hgx⟩ := exists_basicOpen_le_mem s h hW' (chartToBase_mem s W hW x)
  have hoi := isOpenImmersion_smallChart s h hW hW' g hgle
  have hrange := opensRange_smallChart s h hW hW' g hgle
  have hoiq := isOpenImmersion_bigChart s h hW' g hgle
  have hyx : chartToBase s W hW y = chartToBase s W hW x := by
    rw [← chartToBase_projInclusionMap s h hW hW' y, ← chartToBase_projInclusionMap s h hW hW' x]
    exact congrArg (chartToBase s W' hW') hxy.symm
  obtain ⟨x', hx'eq⟩ : x ∈ (projInclusionMap s (s.base.basicOpen g) W hgle
      (hW'.basicOpen g) hW).opensRange := by
    rw [hrange]
    exact hgx
  obtain ⟨y', hy'eq⟩ : y ∈ (projInclusionMap s (s.base.basicOpen g) W hgle
      (hW'.basicOpen g) hW).opensRange := by
    rw [hrange]
    exact (show chartToBase s W hW y ∈ _ from hyx ▸ hgx)
  have hxy' : x' = y' := by
    refine (projInclusionMap s (s.base.basicOpen g) W' (hgle.trans h) (hW'.basicOpen g)
      hW').isOpenEmbedding.injective ?_
    rw [bigChart_eq s h hW hW' g hgle x', bigChart_eq s h hW hW' g hgle y', hx'eq, hy'eq, hxy]
  rw [← hx'eq, ← hy'eq, hxy']

/-- For affine opens `W ≤ W'`, the morphism `Proj 𝒜(W) ⟶ Proj 𝒜(W')` is an open immersion
([Stacks, Tag 01NO]). -/
theorem isOpenImmersion_projInclusionMap {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') :
    IsOpenImmersion (projInclusionMap s W W' h hW hW') := by
  refine IsOpenImmersion.of_forall_source_exists _ (injective_projInclusionMap s h hW hW') ?_
  intro x
  obtain ⟨g, hgle, hgx⟩ := exists_basicOpen_le_mem s h hW' (chartToBase_mem s W hW x)
  refine ⟨_, projInclusionMap s (s.base.basicOpen g) W hgle (hW'.basicOpen g) hW,
    isOpenImmersion_smallChart s h hW hW' g hgle, ?_, ?_⟩
  · rw [opensRange_smallChart s h hW hW' g hgle]
    exact hgx
  · rw [← projInclusionMap_comp s (s.base.basicOpen g) W W' hgle h (hW'.basicOpen g) hW hW']
    exact isOpenImmersion_bigChart s h hW' g hgle

/-- For affine opens `W ≤ W'`, the image of `Proj 𝒜(W) ⟶ Proj 𝒜(W')` is the inverse image of `W`
([Stacks, Tag 01NO]). -/
theorem opensRange_projInclusionMap {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') :
    letI := isOpenImmersion_projInclusionMap s h hW hW'
    (projInclusionMap s W W' h hW hW').opensRange = chartToBase s W' hW' ⁻¹ᵁ W := by
  have hoi := isOpenImmersion_projInclusionMap s h hW hW'
  apply le_antisymm
  · rintro z ⟨x, rfl⟩
    change chartToBase s W' hW' (projInclusionMap s W W' h hW hW' x) ∈ W
    rw [chartToBase_projInclusionMap]
    exact chartToBase_mem s W hW x
  · intro z hz
    obtain ⟨g, hgle, hgz⟩ :=
      exists_basicOpen_le_mem s h hW' (show chartToBase s W' hW' z ∈ W from hz)
    have hoiq := isOpenImmersion_bigChart s h hW' g hgle
    have hrq : (projInclusionMap s (s.base.basicOpen g) W' (hgle.trans h)
        (hW'.basicOpen g) hW').opensRange = chartToBase s W' hW' ⁻¹ᵁ s.base.basicOpen g :=
      opensRange_projInclusionMap_of_eq_basicOpen s hW' g rfl (hgle.trans h) (hW'.basicOpen g)
    have hzq : z ∈ (projInclusionMap s (s.base.basicOpen g) W' (hgle.trans h)
        (hW'.basicOpen g) hW').opensRange := by
      rw [hrq]
      exact hgz
    obtain ⟨w, hw⟩ := hzq
    exact ⟨projInclusionMap s (s.base.basicOpen g) W hgle (hW'.basicOpen g) hW w,
      by rw [← bigChart_eq s h hW hW' g hgle w, hw]⟩

/-- The form of `opensRange_projInclusionMap` that `DCAG.RelativeProj.Data` uses. -/
theorem projInclusionToOpen_preimage_eq_opensRange {W W' : s.base.Opens} (h : W ≤ W')
    (hW : IsAffineOpen W) (hW' : IsAffineOpen W') :
    letI := isOpenImmersion_projInclusionMap s h hW hW'
    projInclusionToOpen s W' hW' ⁻¹ᵁ (s.base.homOfLE h).opensRange =
      (projInclusionMap s W W' h hW hW').opensRange := by
  have hoi := isOpenImmersion_projInclusionMap s h hW hW'
  rw [projInclusionToOpen_preimage_opensRange s W W' h hW',
    opensRange_projInclusionMap s h hW hW']

/-- The charts `Proj 𝒜(U)` as glueing data of a relative `Proj`. -/
noncomputable def chartData :
    Data (fun W : s.base.affineOpens ↦ s.sectionRingGrading W.1) :=
  localData s (fun {X Y} hXY ↦ isOpenImmersion_projInclusionMap s hXY X.2 Y.2)
    (fun {X Y} hXY ↦ projInclusionToOpen_preimage_eq_opensRange s hXY X.2 Y.2)

/-- The relative `Proj` of a quasi-coherent graded algebra, glued from the schemes `Proj 𝒜(U)` for
the affine opens `U` of the base. -/
@[stacks 01NQ, ega "II 3.1.2", ega "II 8.3.1" "more general"]
noncomputable def relativeProj : Scheme.{u} := (chartData s).relativeProj

/-- The morphism from the relative `Proj` to its base. -/
@[stacks 01NQ]
noncomputable def relativeProjToBase : relativeProj s ⟶ s.base := (chartData s).toBase

/-- The chart `Proj 𝒜(W)` of the relative `Proj` over an affine open `W`. -/
@[stacks 01NQ]
noncomputable def relativeProjChart (W : s.base.affineOpens) :
    Proj (s.sectionRingGrading W.1) ⟶ relativeProj s := (chartData s).chartι W

/-- The chart over `W` is the inverse image of `W` in the relative `Proj`. -/
@[stacks 01NQ]
theorem relativeProjChart_isPullback (W : s.base.affineOpens) :
    IsPullback (relativeProjChart s W) (projInclusionToOpen s W.1 W.2)
      (relativeProjToBase s) W.1.ι :=
  ((chartData s).isPullback_chartι W).flip

/-- The charts are compatible with the morphisms `Proj 𝒜(W) ⟶ Proj 𝒜(W')`. -/
@[stacks 01NQ]
theorem relativeProjChart_transition {W W' : s.base.affineOpens} (h : W ≤ W') :
    projInclusionMap s W.1 W'.1 h W.2 W'.2 ≫ relativeProjChart s W' = relativeProjChart s W :=
  colimit.w (chartData s).gluingData.functor (homOfLE h)

end DCAG.RelativeProj.Situation
