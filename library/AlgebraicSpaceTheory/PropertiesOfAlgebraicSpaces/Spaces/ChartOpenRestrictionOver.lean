/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartOpenRestrictionOver.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeRestrictionQuasicoherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank

/-!
# The chart restriction on a Zariski open of the chart, read on the open itself

Let `X` be an algebraic space over a scheme `S` of a big fppf site, let `F` be a quasi-coherent
`𝒪_X`-module, let `A` be an étale scheme chart of `X` and let `W` be a Zariski open of
`chartScheme A`. The restriction of the chart restriction `restrictToChart F A` to `W` is
isomorphic to the chart restriction of `F` at the étale chart `(chartOpens B S hS A).obj W` that
`W` cuts out. This holds for the restriction written as the inverse image along `W.ι`, as the
restriction to the slice of the Zariski site at `W`, and as the restriction to the open subspace.

## Main results

* `AlgebraicGeometry.Space.nonempty_pullback_opens_restrictToChart`: the inverse image of the
  chart restriction along `W.ι` is the chart restriction at the chart `W` cuts out.

## Implementation notes

The identification is not definitional: the Zariski sheafification defining
`AlgebraicGeometry.Space.restrictToChart` does not commute with the restriction on the nose. The
equalities `chartScheme ((chartOpens B S hS A).obj W) = W.toScheme` and the identification of the
restricted structure sheaf `LocallyFreeRank.restrictRing` with the structure sheaf of that chart
scheme are `rfl`, which is what puts the two modules over one sheaf of rings.

The passage between `AlgebraicGeometry.Space.restrictToChart` and
`AlgebraicGeometry.Space.restrictToChartScheme` uses `CategoryTheory.eqToIso` of a `congrArg`
rather than `rw`: `AlgebraicGeometry.Scheme.Modules` is a `def`, so a rewrite motive mixing it with
`SheafOfModules _` is not type-correct at the transparency `rw` checks it at.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03LY](https://stacks.math.columbia.edu/tag/03LY)
* [Stacks Project, Tag 0CZS](https://stacks.math.columbia.edu/tag/0CZS)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : AlgebraicSpaces B S hS)

/-- The inverse image of the chart restriction along a Zariski open of the chart is the chart
restriction at the étale chart that open cuts out. -/
theorem nonempty_pullback_opens_restrictToChart
    (F : Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite)
    (A : SmallEtale B S hS X.1) (W : (chartScheme A).Opens) :
    Nonempty ((Scheme.Modules.pullback W.ι).obj (restrictToChart B S hS X.2 F A) ≅
      restrictToChart B S hS X.2 F ((chartOpens B S hS A).obj W)) := by
  obtain ⟨e⟩ := nonempty_pullback_restrictToChartScheme B S hS X F hF
    (chartOpensHom B S hS X A W)
  exact ⟨eqToIso (congrArg (fun N => (Scheme.Modules.pullback W.ι).obj N)
      (restrictToChart_eq_restrictToChartScheme B S hS X.2 F A)) ≪≫ e ≪≫
    eqToIso (restrictToChart_eq_restrictToChartScheme B S hS X.2 F
      ((chartOpens B S hS A).obj W)).symm⟩

end AlgebraicGeometry.Space

end
