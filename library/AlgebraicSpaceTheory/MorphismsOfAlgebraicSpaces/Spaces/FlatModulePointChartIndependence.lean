/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModulePointChartIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatFiniteTypeModuleFibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction

/-!
# Flatness over the target at a point may be read on any chart diagram

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site and let
`F` be a quasi-coherent `𝒪_X`-module. `AlgebraicGeometry.Space.IsFlatOverAtPoint`, flatness of
`F` over `Y` at a point, is stated by existentially quantifying over commuting squares of étale
scheme charts. The condition does not depend on the square: at the point cut out by a point `u`
of the source chart of one square it holds exactly when the restriction of `F` to that square's
source chart is flat over its target chart at `u`.

For a morphism `α : W ⟶ V` of the big fppf site, the condition at a point of the algebraic space
`h_W` is flatness, in the ringed-space sense, of the comparison
`AlgebraicGeometry.Space.representedZariskiRestriction` of the module over the morphism of
representing schemes at the corresponding point of the scheme `W`.

## Main results

* `AlgebraicGeometry.Space.isFlatOverAtPoint_iff_isFlatOverAtOnChartDiagram`: the condition at a
  point of the source chart of an arbitrary chart diagram.

## References

* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
* [Stacks Project, Tag 0DLR](https://stacks.math.columbia.edu/tag/0DLR)
* [Stacks Project, Tag 08KT](https://stacks.math.columbia.edu/tag/08KT)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Reading the condition on one chart diagram -/

/-- For a quasi-coherent `𝒪_X`-module `F`, a commuting square `d` of étale scheme charts of `f`
and a point `u` of its source chart, the module is flat over `Y` at the point of `|X|` cut out by
`u` exactly when the restriction of `F` to the source chart is flat over the target chart at
`u`. -/
theorem isFlatOverAtPoint_iff_isFlatOverAtOnChartDiagram {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) (u : etaleChartScheme B S hS d.U) :
    IsFlatOverAtPoint B S hS X.2 f.hom F (pointOfEtaleChart B S hS d.U u) ↔
      IsFlatOverAtOnChartDiagram B S hS X.2 F d u :=
  have := hF
  (isFlatOverAtOnChartDiagram_iff_mem_flatLocus B S hS f F d u).symm

end AlgebraicGeometry.Space

end
