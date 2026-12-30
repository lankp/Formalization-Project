/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartPushBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.IdealSheafDataFromCartesian
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalChartFunctoriality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleHomDescentSingleChart

/-!
# The chart transport of a morphism of `𝒪_X`-modules at two charts

Let `F` be an algebraic space over a scheme `S` of a big fppf site `B`, let `M` and `N` be
presheaves of modules over the structure presheaf of its small étale site, let `A` be an étale
chart and let `α : M|_A ⟶ N|_A` be a morphism of the restrictions to the slice of the small étale
site at `A`. For a morphism of charts `k : A' ⟶ A`, this file relates the relocalization
`AlgebraicGeometry.Space.homRestr … k α` to the components of `α` over Zariski opens of
`chartScheme A`, and proves the étale base-change comparison for the chart restriction of a
quasi-coherent module.

A Zariski open `V` of `chartScheme A` cuts out an étale chart `openChart A V` of `F`, and its
preimage under `chartSchemeMap k` cuts out one of `A'`; `AlgebraicGeometry.Space.openChartRestrict`
is the morphism of charts between them, and it sits in a commuting square over `k`. The component
of `homRestr … k α` over an open of `chartScheme A'` lying over `V` is the relocalization along
`openChartRestrict` of the component of `α` over `V`.

## Main results

* `AlgebraicGeometry.Space.ofArrows_openChartInclusion_mem_topology`: a family of Zariski opens
  covering a chart's scheme induces a covering sieve of the chart in the small étale site.
* `AlgebraicGeometry.Space.bijective_sectionsBaseChange_openChartRestrict`: the étale base-change
  comparison for the chart restriction of a quasi-coherent module. Over an affine open of
  `chartScheme A'` lying over an affine open of `chartScheme A`, the sections of a quasi-coherent
  `𝒪_F`-module are the base change of its sections over the larger open.
* `AlgebraicGeometry.Space.support_compl_idealSheafDataOfChart` and
  `AlgebraicGeometry.Space.le_preimage_support_compl_idealSheafDataOfChart`: the open over which
  the chartwise sheaf of ideals is trivial is pulled back along a morphism of charts, so an open
  of the smaller chart's scheme off the support lies over the corresponding open of the larger
  one.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
* [Stacks Project, Tag 03G6](https://stacks.math.columbia.edu/tag/03G6)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 07UM](https://stacks.math.columbia.edu/tag/07UM)
-/

@[expose] public section

open CategoryTheory Opposite AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-! ### The squares of charts cut out by Zariski opens -/

/-- **The square over a morphism of charts cut out by an open lying over a Zariski open.**  Let
`k : A' ⟶ A` be a morphism of charts, let `V` be a Zariski open of `chartScheme A` and let `U` be
a Zariski open of `chartScheme A'` inside the preimage of `V`.  The chart `openChart A' U` maps
to `openChart A V`, over `k`. -/
theorem openChartHomOfLE_comp_openChartRestrict_comp_openChartInclusion
    {A A' : SmallEtale B S hS F} (k : A' ⟶ A) (V : (chartScheme A).Opens)
    {U : (chartScheme A').Opens} (hU : U ≤ chartSchemeMap k ⁻¹ᵁ V) :
    (openChartHomOfLE B S hS F A' hU ≫ openChartRestrict B S hS F k V) ≫
        openChartInclusion B S hS F A V =
      openChartInclusion B S hS F A' U ≫ k := by
  rw [Category.assoc, openChartRestrict_comp_openChartInclusion, ← Category.assoc,
    openChartHomOfLE_comp_openChartInclusion]

/-- **A family of Zariski opens covering a chart's scheme induces a covering sieve of the
chart** in the small étale site. -/
theorem ofArrows_openChartInclusion_mem_topology (A : SmallEtale B S hS F) {ι : Type*}
    (Ω : ι → (chartScheme A).Opens) (hΩ : ⨆ i, Ω i = ⊤) :
    Sieve.ofArrows (fun i => openChart B S hS F A (Ω i))
        (fun i => openChartInclusion B S hS F A (Ω i)) ∈
      SmallEtale.topology B S hS F A := by
  refine SmallEtale.ofArrows_mem_topology B S hS F _ _ ?_
  rw [Scheme.ofArrows_mem_etalePrecoverage_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ etale_toScheme_toOver_map B S hS F _⟩
  have hx : x ∈ (⊤ : (chartScheme A).Opens) := trivial
  rw [← hΩ] at hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨y, hy⟩ := (Scheme.Opens.range_ι (X := chartScheme A) (Ω i)).ge hi
  refine ⟨i, y, ?_⟩
  rwa [toScheme_map_toOver_map_openChartInclusion B S hS F A (Ω i)]

/-! ### Naturality of the chart transport in the chart -/

variable (M N : PresheafOfModules.{u} (DCAG.ringPresheaf (smallEtaleStructurePresheaf B S hS F hF)))

/-! ### The étale base-change comparison on sections -/

/-- **The étale base-change comparison for the chart restriction of a quasi-coherent
`𝒪_F`-module.**  Let `k : A' ⟶ A` be a morphism of étale charts, let `V` be an affine open of
`chartScheme A` and let `U` be an affine open of `chartScheme A'` lying over `V`.  Then the
sections of a quasi-coherent `𝒪_F`-module over the chart cut out by `U` are the base change,
along the induced map of rings of sections, of its sections over the chart cut out by `V`. -/
theorem bijective_sectionsBaseChange_openChartRestrict (G : Modules.{u, u} B S hS F hF)
    (hG : G.IsQuasicoherentOnSite) {A A' : SmallEtale B S hS F} (k : A' ⟶ A)
    {V : (chartScheme A).Opens} {U : (chartScheme A').Opens}
    (hV : IsAffineOpen V) (hU : IsAffineOpen U) (hUV : U ≤ chartSchemeMap k ⁻¹ᵁ V) :
    Function.Bijective (sectionsBaseChange G
      (openChartHomOfLE B S hS F A' hUV ≫ openChartRestrict B S hS F k V)) :=
  bijective_sectionsBaseChange_of_isQuasicoherentOnSite B S hS F hF G hG
    (show IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj
      (openChart B S hS F A V)) from hV)
    (show IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj
      (openChart B S hS F A' U)) from hU) _

/-! ### Compatibility with the chartwise sheaf of ideals -/

section IdealSheafData

variable (X : AlgebraicSpaces B S hS)
  (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
  (hI : IsCartesianOnAffineCharts I.toSheafOfModules)

/-- **The open over which the chartwise sheaf of ideals is trivial is pulled back along a
morphism of charts.**  The complement of the support of
`AlgebraicGeometry.Space.idealSheafDataOfChart` at the smaller chart is the preimage of the one
at the larger chart. -/
theorem support_compl_idealSheafDataOfChart {A A' : SmallEtale B S hS X.1} (m : A' ⟶ A) :
    ((idealSheafDataOfChart B S hS X I hI A').support.compl : (chartScheme A').Opens) =
      chartSchemeMap m ⁻¹ᵁ
        ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens) := by
  rw [← comap_idealSheafDataOfChart B S hS X I hI m, Scheme.IdealSheafData.support_comap]
  rfl

end IdealSheafData

end AlgebraicGeometry.Space

end
