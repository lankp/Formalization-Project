/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartDiagramCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.FreeSections
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Ring
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.LocalGeneration
public import Preliminaries.ModulesOnSites.Sheaf.FinitePresentationSections
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.LocallyPrincipalPullback

/-!
# Affine chart diagrams over a morphism of algebraic spaces

Let $g : X → X'$ be a morphism of algebraic spaces. The affine étale charts of $X$ that map to an
affine étale chart of $X'$ over $g$ form a basis of the small étale site of $X$.

## Main definitions

* `AlgebraicGeometry.Space.HasAffineChartDiagram`: an affine étale chart of $X$ that maps to an
  affine étale chart of $X'$ over $g$.

## Main results

* `AlgebraicGeometry.Space.exists_hasAffineChartDiagram`: each point of an étale chart of $X$ lifts
  to such a chart.
* `AlgebraicGeometry.Space.mem_topology_of_hasAffineChartDiagram`: a sieve that contains all
  morphisms from such charts is covering.

## References

* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' : AlgebraicSpaces B S hS}

/-- An étale chart $W$ of $X$ is affine and maps to an affine étale chart of $X'$ over $g : X → X'$;
it is then the chart of $X$ in a commutative square of $g$ and a morphism of affine étale charts. -/
def HasAffineChartDiagram (g : X ⟶ X') (W : SmallEtale B S hS X.1) : Prop :=
  IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left) ∧
    ∃ (V : SmallEtale B S hS X'.1) (q : W.1.left ⟶ V.1.left),
      yoneda.map q ≫ V.1.hom = W.1.hom ≫ g.hom ∧
        IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left)

/-- For each point `z` of an étale chart $U$ of $X$ there is a morphism $W → U$ of étale charts with
a point of $W$ above `z`, such that $W$ is affine and maps to an affine étale chart of $X'$ over
`g`. -/
theorem exists_hasAffineChartDiagram (g : X ⟶ X') (U : SmallEtale B S hS X.1)
    (z : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj U)) :
    ∃ (W : SmallEtale B S hS X.1) (a : W ⟶ U), HasAffineChartDiagram B S hS g W ∧
      ∃ z' : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS X.1).obj W),
        (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS X.1).map a) z' = z := by
  obtain ⟨A₀, g₀, hg₀S, hg₀E⟩ := X'.2.exists_atlas
  obtain ⟨V₁, π₁, q₁, hq₁, z₁, hz₁⟩ :=
    exists_chart_over B S hS g U ⟨CostructuredArrow.mk g₀, hg₀E⟩ hg₀S z
  obtain ⟨U'', ι', hU''aff, y'', hy''⟩ := exists_affine_chart_at B S hS X'.1
    (⟨CostructuredArrow.mk g₀, hg₀E⟩ : SmallEtale B S hS X'.1)
    (((BigFppfOver.toScheme B S hS).map q₁) z₁)
  obtain ⟨T₂, π₂, p₂, hp₂, -, w₂, hw₂, -⟩ :=
    exists_chart_pullback B S hS g V₁ q₁ hq₁ ι' z₁ y'' hy''.symm
  obtain ⟨T₃, π₃, hT₃aff, w₃, hw₃⟩ := exists_affine_chart_at B S hS X.1 T₂ w₂
  refine ⟨T₃, π₃ ≫ π₂ ≫ π₁,
    ⟨hT₃aff, U'', (SmallEtale.toOver B S hS X.1).map π₃ ≫ p₂, ?_, hU''aff⟩, w₃, ?_⟩
  · rw [Functor.map_comp, Category.assoc, hp₂, ← Category.assoc]
    exact congrArg (fun φ ↦ φ ≫ g.hom) (CostructuredArrow.w (π₃.hom))
  · rw [Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply,
      Functor.map_comp, Functor.map_comp, Scheme.Hom.comp_apply, hw₃, hw₂, hz₁]

/-- A sieve on an étale chart $U$ of $X$ is covering if it contains all morphisms to $U$ from affine
charts that map to an affine étale chart of $X'$ over `g`. -/
theorem mem_topology_of_hasAffineChartDiagram (g : X ⟶ X') (U : SmallEtale B S hS X.1)
    (R : Sieve U)
    (hR : ∀ ⦃W : SmallEtale B S hS X.1⦄ (a : W ⟶ U),
      HasAffineChartDiagram B S hS g W → R a) :
    R ∈ SmallEtale.topology B S hS X.1 U := by
  refine smallEtale_sieve_of_pointwise_covering B S hS X.1 U R fun z ↦ ?_
  obtain ⟨W, a, hW, z', hz'⟩ := exists_hasAffineChartDiagram B S hS g U z
  exact ⟨W, a, hR a hW, z', hz'⟩

end AlgebraicGeometry.Space

end
