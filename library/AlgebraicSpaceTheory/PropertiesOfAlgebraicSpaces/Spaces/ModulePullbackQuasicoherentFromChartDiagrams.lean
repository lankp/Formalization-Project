/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModulePullbackQuasicoherentFromChartDiagrams.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import Preliminaries.CohomologyOnSites.Localization.RestrictionPreservesInjectivesEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.ToposInverseImageExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartDiagramCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartModulePullbackSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSpaceGlobalPresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackQuasicoherence

/-!
# Pullback of quasi-coherent modules

For each morphism $f : X → Y$ of algebraic spaces, the pullback $f^*$ sends quasi-coherent
$𝒪_Y$-modules to quasi-coherent $𝒪_X$-modules (Tag 03GA).

## Main definitions

* `AlgebraicGeometry.Space.affineChartDiagramCharts`: the family of étale charts of $X$ that map to
  an affine étale chart of $Y$ over $f$.

## Main results

* `AlgebraicGeometry.Space.coversTop_affineChartDiagramCharts`: this family covers $X$.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite`: the
  pullback of a quasi-coherent module is quasi-coherent.

## References

* [Stacks Project, Tag 03GA](https://stacks.math.columbia.edu/tag/03GA)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The family of étale charts of $X$ that map to an affine étale chart of $Y$ over `f`. -/
def affineChartDiagramCharts (f : X ⟶ Y) :
    {W : SmallEtale B S hS X.1 // HasAffineChartDiagram B S hS f W} → SmallEtale B S hS X.1 :=
  Subtype.val

/-- The étale charts of $X$ that map to an affine étale chart of $Y$ over `f` cover $X$. -/
theorem coversTop_affineChartDiagramCharts (f : X ⟶ Y) :
    (SmallEtale.topology B S hS X.1).CoversTop (affineChartDiagramCharts B S hS f) := fun U ↦
  mem_topology_of_hasAffineChartDiagram B S hS f U _
    fun {W} _ hW ↦ ⟨⟨W, hW⟩, ⟨𝟙 W⟩⟩

/-- The pullback of a quasi-coherent $𝒪_Y$-module along a morphism $f : X → Y$ of algebraic spaces
is quasi-coherent (Tag 03GA). -/
@[stacks 03GA "the pullback functor preserves quasi-coherence"]
theorem isQuasicoherentOnSite_modulePullback_of_isQuasicoherentOnSite (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS Y.1 Y.2) (hF : F.IsQuasicoherentOnSite) :
    ((modulePullback B S hS f).obj F).IsQuasicoherentOnSite := by
  refine isQuasicoherentOnSite_of_coversTop_etaleModulePullback B S hS X
    (affineChartDiagramCharts B S hS f) (coversTop_affineChartDiagramCharts B S hS f) _
    fun i ↦ ?_
  obtain ⟨-, V, q, hq, hVaff⟩ := i.2
  have hfac : chartToSpace B S hS X i.1 ≫ f =
      chartSpaceMapOver B S hS q ≫ chartToSpace B S hS Y V :=
    (chartSpaceMapOver_comp_chartToSpace B S hS f q hq).symm
  refine SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((modulePullbackIsoEtaleModulePullback B S hS (chartToSpace B S hS X i.1)
      (isEtale_chartToSpace B S hS X i.1)).app _) ?_
  exact SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((modulePullbackCompIso B S hS (chartToSpace B S hS X i.1) f).app F).symm
    (isQuasicoherentOnSite_modulePullback_of_affineChartFactorization B S hS
      (chartToSpace B S hS X i.1 ≫ f) V hVaff (chartSpaceMapOver B S hS q) hfac F hF)

end AlgebraicGeometry.Space

end
