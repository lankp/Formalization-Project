/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjBundleProjectiveSpace/Descent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjBaseChange.Generic
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjGlue.Basic
public import SchemeTheory.Schemes.LimitApproxFunctor.Stage

/-!
# The relative homogeneous spectrum is determined by its charts

A scheme over `S` with charts `Proj Γ(U, 𝒜)`, cartesian over the affine opens `U` of `S` and
compatible with the transition morphisms, is isomorphic over `S` to the relative homogeneous
spectrum of `𝒜`.

## Main definitions

* `ChartFamily`: a chart family on a scheme `Y` over `S`: for every affine open `U` of `S` a
  morphism from `Proj Γ(U, 𝒜)`, cartesian over the inclusion of `U` and compatible with the
  transition morphisms.
* `desc`: the morphism `Proj_S(𝒜) ⟶ Y` induced by a chart family.
* `iso`: a scheme over the base with a chart family is the relative homogeneous spectrum.

## Main results

* `isIso_desc`: the comparison morphism is an isomorphism.
* `iso_hom_comp`: the isomorphism is an isomorphism over the base.
* `chart_iso_hom`: the isomorphism carries each chart of `Proj_S(𝒜)` to the given chart of `Y`.

## References

* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01LH](https://stacks.math.columbia.edu/tag/01LH)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.AlgebraicGeometry.RelativeProj DCAG.AlgebraicGeometry.RelativeProjGlue

namespace DCAG.AlgebraicGeometry.RelativeProjDescent

universe u

variable {S : Scheme.{u}} (𝒜 : GradedAlgebra S)

/-- A chart family on a scheme `Y` over `S`: for every affine open `U` of `S` a morphism from `Proj
Γ(U, 𝒜)`, cartesian over the inclusion of `U` and compatible with the transition morphisms. -/
structure ChartFamily (Y : Scheme.{u}) (p : Y ⟶ S) where
  /-- The chart over an affine open of the base. -/
  chart (U : S.AffineZariskiSite) : 𝒜.projOver U ⟶ Y
  /-- Each chart is the inverse image of its affine open. -/
  isPullback (U : S.AffineZariskiSite) :
    IsPullback (𝒜.toOpen U) (chart U) U.toOpens.ι p
  /-- The charts are compatible with the transition morphisms. -/
  transition {U V : S.AffineZariskiSite} (φ : U ⟶ V) :
    (chartFunctor 𝒜).map φ ≫ chart V = chart U

/-- The inverse images of the affine opens of the base cover every scheme over the base. -/
theorem iSup_preimage_eq_top {Y : Scheme.{u}} (p : Y ⟶ S) :
    ⨆ U : S.AffineZariskiSite, p ⁻¹ᵁ U.toOpens = (⊤ : Y.Opens) := by
  have h : (⨆ U : S.AffineZariskiSite, U.toOpens) = (⊤ : S.Opens) := by
    simpa using (Scheme.AffineZariskiSite.directedCover S).iSup_opensRange
  have h2 : p ⁻¹ᵁ (⨆ U : S.AffineZariskiSite, U.toOpens)
      = ⨆ U : S.AffineZariskiSite, p ⁻¹ᵁ U.toOpens :=
    TopologicalSpace.Opens.map_iSup _ _
  rw [← h2, h]
  simp

namespace ChartFamily

variable {𝒜} {Y : Scheme.{u}} {p : Y ⟶ S} (c : ChartFamily 𝒜 Y p)

/-- A chart family, as a cocone on the chart functor. -/
def cocone : Cocone (relativeGluingData 𝒜).functor where
  pt := Y
  ι :=
    { app := c.chart
      naturality := fun {_U _V} φ ↦
        (c.transition φ).trans (Category.comp_id (c.chart _U)).symm }

/-- The morphism `Proj_S(𝒜) ⟶ Y` induced by a chart family. -/
def desc : relativeProj 𝒜 ⟶ Y :=
  colimit.desc _ c.cocone

/-- The comparison morphism carries the chart over an affine open to the given chart. -/
@[reassoc (attr := simp)]
theorem chart_desc (U : S.AffineZariskiSite) :
    RelativeProjGlue.chart 𝒜 U ≫ c.desc = c.chart U :=
  colimit.ι_desc c.cocone U

/-- On the chart over an affine open, the comparison morphism is a morphism over the base. -/
theorem chart_desc_comp (U : S.AffineZariskiSite) :
    RelativeProjGlue.chart 𝒜 U ≫ c.desc ≫ p
      = RelativeProjGlue.chart 𝒜 U ≫ relativeProjToBase 𝒜 := by
  rw [← Category.assoc, c.chart_desc, chart_relativeProjToBase, ← 𝒜.toOpen_ι U]
  exact ((c.isPullback U).w).symm

/-- The comparison morphism is a morphism over the base. -/
theorem desc_comp : c.desc ≫ p = relativeProjToBase 𝒜 :=
  colimit.hom_ext fun U ↦ (Category.assoc _ _ _).trans (c.chart_desc_comp U)

/-- Each chart of `Y` is an open immersion, being a base change of the inclusion of an affine open.
-/
theorem isOpenImmersion_chart (U : S.AffineZariskiSite) :
    IsOpenImmersion (c.chart U) :=
  MorphismProperty.of_isPullback (c.isPullback U) inferInstance

/-- The range of the chart of `Y` over an affine open is the inverse image of that open. -/
theorem range_chart (U : S.AffineZariskiSite) :
    Set.range (c.chart U).base = (p ⁻¹ᵁ U.toOpens : Set Y) := by
  have : IsOpenImmersion (c.chart U) := c.isOpenImmersion_chart U
  have h := AlgebraicGeometry.preimage_opensRange_of_isPullback (c.isPullback U).flip
  rw [Scheme.Opens.opensRange_ι] at h
  exact congrArg (fun V : Y.Opens ↦ (V : Set Y)) h.symm

/-- The square of the two charts over an affine open, the morphism `desc` and the identity is
cartesian. -/
theorem isPullback_chart_desc (U : S.AffineZariskiSite) :
    IsPullback (RelativeProjGlue.chart 𝒜 U) (𝟙 (𝒜.projOver U)) c.desc (c.chart U) := by
  refine IsPullback.of_bot ?_ (by simp) (c.isPullback U).flip
  rw [Category.id_comp, c.desc_comp]
  exact (isPullback_chart 𝒜 U).flip

/-- The comparison morphism is an isomorphism. -/
instance isIso_desc : IsIso c.desc := by
  refine DCAG.AlgebraicGeometry.ProjBaseChange.isIso_of_isPullback_cover c.desc
    (fun U : S.AffineZariskiSite ↦ p ⁻¹ᵁ U.toOpens) (iSup_preimage_eq_top p)
    (fun U ↦ 𝒜.projOver U) c.chart c.isOpenImmersion_chart c.range_chart
    (fun U ↦ 𝒜.projOver U) (fun U ↦ RelativeProjGlue.chart 𝒜 U) (fun _ ↦ 𝟙 _)
    c.isPullback_chart_desc (fun _ ↦ inferInstance)

/-- A scheme over the base with a chart family is the relative homogeneous spectrum. -/
def iso : relativeProj 𝒜 ≅ Y :=
  asIso c.desc

/-- The isomorphism is an isomorphism over the base. -/
theorem iso_hom_comp : c.iso.hom ≫ p = relativeProjToBase 𝒜 :=
  c.desc_comp

/-- The isomorphism carries each chart of `Proj_S(𝒜)` to the given chart of `Y`. -/
theorem chart_iso_hom (U : S.AffineZariskiSite) :
    RelativeProjGlue.chart 𝒜 U ≫ c.iso.hom = c.chart U :=
  c.chart_desc U

end ChartFamily

end DCAG.AlgebraicGeometry.RelativeProjDescent

end
