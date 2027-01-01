/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartSquares.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Étale morphisms and squares of étale charts

A morphism of algebraic spaces is étale if and only if it is étale on every étale chart.

## References

* [Stacks Project, Tag 03XT](https://stacks.math.columbia.edu/tag/03XT)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

/-- A morphism of algebraic spaces is étale if and only if the morphism of schemes of every square
of étale charts is étale. -/
@[stacks 03XT "(1) and (7)"]
theorem isEtale_iff_holdsOnEveryEtaleChart
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) (f : X ⟶ Y) :
    IsEtale B S hS f ↔
      HoldsOnEveryEtaleChart B S hS
        (@AlgebraicGeometry.Etale.{u} : MorphismProperty Scheme.{u}) f := by
  refine ⟨fun hf U V p q α hp hq hcomm ↦
    etale_of_etale_charts B S hS (p ≫ f) q (hf U p hp) hq α hcomm, fun hcharts ↦ ?_⟩
  obtain ⟨V, q, hqSurj, hqEtale⟩ := hY.exists_atlas
  obtain ⟨U, p, α, hcomm, hpSurj, hpEtale⟩ :=
    exists_surjective_etale_presentation_lift B S hS hX hY f V q hqSurj hqEtale
  exact (isEtale_iff_exists_etale_chart_square B S hS hX hY f).2
    ⟨U, V, p, q, α, hcomm, hpSurj, hpEtale, hqEtale,
      hcharts U V p q α hpEtale hqEtale hcomm.symm⟩

end AlgebraicGeometry.Space

end
