/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartPushBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleHomDescentSingleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SeparatedEtaleDiagonalChartFunctoriality
public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource

/-!
# Zariski opens of étale charts and morphisms of charts

Let `k : A' ⟶ A` be a morphism of étale charts of an algebraic space `F`. An open `V` of `A` and an
open `U` of `A'` with `k(U) ⊆ V` are étale charts of `F`, and `k` gives a morphism `U ⟶ V`.

## Main results

* `AlgebraicGeometry.Space.ofArrows_openChartInclusion_mem_topology`: an open covering of a chart is
  a covering in the small étale site.
* `AlgebraicGeometry.Space.bijective_sectionsBaseChange_openChartRestrict`: for a quasi-coherent
  module `G` and affine `U` and `V`, the module `G(U)` is the base change of `G(V)`.
* `AlgebraicGeometry.Space.support_compl_idealSheafDataOfChart`: the open where a quasi-coherent
  ideal is trivial is compatible with morphisms of charts.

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

/-- Let `k : A' ⟶ A` be a morphism of étale charts, `V` an open of `A` and `U` an open of `A'` with
`U ⊆ k⁻¹(V)`. Then the morphism `U ⟶ V` lies over `k`. -/
theorem openChartHomOfLE_comp_openChartRestrict_comp_openChartInclusion
    {A A' : SmallEtale B S hS F} (k : A' ⟶ A) (V : (chartScheme A).Opens)
    {U : (chartScheme A').Opens} (hU : U ≤ chartSchemeMap k ⁻¹ᵁ V) :
    (openChartHomOfLE B S hS F A' hU ≫ openChartRestrict B S hS F k V) ≫
        openChartInclusion B S hS F A V =
      openChartInclusion B S hS F A' U ≫ k := by
  rw [Category.assoc, openChartRestrict_comp_openChartInclusion, ← Category.assoc,
    openChartHomOfLE_comp_openChartInclusion]

/-- Opens that cover the scheme of an étale chart cover the chart in the small étale site. -/
theorem ofArrows_openChartInclusion_mem_topology (A : SmallEtale B S hS F) {ι : Type*}
    (Ω : ι → (chartScheme A).Opens) (hΩ : ⨆ i, Ω i = ⊤) :
    Sieve.ofArrows (fun i ↦ openChart B S hS F A (Ω i))
        (fun i ↦ openChartInclusion B S hS F A (Ω i)) ∈
      SmallEtale.topology B S hS F A := by
  refine SmallEtale.ofArrows_mem_topology B S hS F _ _ ?_
  rw [_root_.AlgebraicGeometry.ofArrows_mem_etalePrecoverage_iff]
  refine ⟨fun x ↦ ?_, fun i ↦ etale_toScheme_toOver_map B S hS F _⟩
  have hx : x ∈ (⊤ : (chartScheme A).Opens) := trivial
  rw [← hΩ] at hx
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨y, hy⟩ := (Scheme.Opens.range_ι (X := chartScheme A) (Ω i)).ge hi
  refine ⟨i, y, ?_⟩
  rwa [toScheme_map_toOver_map_openChartInclusion B S hS F A (Ω i)]

/-! ### The étale base-change comparison on sections -/

/-- Let `G` be a quasi-coherent `𝒪_F`-module, `k : A' ⟶ A` a morphism of étale charts, `V` an affine
open of `A` and `U` an affine open of `A'` with `U ⊆ k⁻¹(V)`. Then `G(U)` is the base change of
`G(V)` along `𝒪(V) ⟶ 𝒪(U)`. -/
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

/-- Let `I` be a quasi-coherent ideal of `𝒪_X` and `m : A' ⟶ A` a morphism of étale charts. The
complement of the support of `I` on `A'` is the preimage of that on `A`. -/
theorem support_compl_idealSheafDataOfChart {A A' : SmallEtale B S hS X.1} (m : A' ⟶ A) :
    ((idealSheafDataOfChart B S hS X I hI A').support.compl : (chartScheme A').Opens) =
      chartSchemeMap m ⁻¹ᵁ
        ((idealSheafDataOfChart B S hS X I hI A).support.compl : (chartScheme A).Opens) := by
  refine TopologicalSpace.Opens.ext ?_
  rw [← comap_idealSheafDataOfChart B S hS X I hI m, Scheme.IdealSheafData.support_comap]
  exact (Set.preimage_compl).symm

end IdealSheafData

end AlgebraicGeometry.Space
