/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/ChartSystemMorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.StagesReindex
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedRelationSystem

/-!
# Functoriality of a chart system in the scheme-valued point

An `AlgebraicGeometry.Space.AffineChartSystem` for an inverse system `D : I ⥤ _` at a stage `i₀`
is built from an affine scheme-valued point `f₀ : yoneda U₀ ⟶ D i₀`, and its value at a stage `j`
represents the base change `Dⱼ ×_{D i₀} U₀`. A morphism `τ` of two such points over `D i₀` induces
a morphism of the chart systems they produce, natural in the stage. On rings of global sections
it gives maps compatible with the transition morphisms and with the projections of the limits.

## Main results

* `AlgebraicGeometry.Space.AffineChartSystem.stageMap_naturality` and
  `AlgebraicGeometry.Space.AffineChartSystem.baseMap_naturality`: the two projections of a chart
  are natural in the stage.
* `isSectionsColimit_of_equalizerPresentation_of_relationChart`, in the namespace
  `AlgebraicGeometry.Space.LimitSituation`: for an affine point `U₀ ⟶ X₀` whose relation
  `R₀ = U₀ ×_{X₀} U₀` is affine, if the sections of the stages and of the limit are equalizers of
  the two restriction maps from `Uᵢ` to `Rᵢ` and from `U` to `R`, compatibly with the transition
  maps and the projections, then the sections of the limit are the filtered colimit of the
  sections of the stages.

## References

* [Stacks Project, Tag 07SI](https://stacks.math.columbia.edu/tag/07SI)
* [Stacks Project, Tag 07SF](https://stacks.math.columbia.edu/tag/07SF)
* [Stacks Project, Tag 03WF](https://stacks.math.columbia.edu/tag/03WF)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Cardinal Opposite

universe v u

namespace AlgebraicGeometry

/-! ### Global sections of a morphism of inverse systems of schemes -/

namespace Space

/-! ### Naturality of the two projections of a chart -/

section Naturality

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {I : Type u} [Category.{u} I] {i₀ : I}
  {D : I ⥤ (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {U₀ : BigAffineFppf B S hS}
  {f₀ : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj U₀) ⟶ D.obj i₀}

namespace AffineChartSystem

variable (C : AffineChartSystem B S hS i₀ D U₀ f₀)

/-- The isomorphism of a chart system with the base change diagram is natural in the stage. -/
private theorem siteDiagram_map_comp_iso_hom_app {j k : Over i₀} (g : j ⟶ k) :
    yoneda.map (C.siteDiagram.map g) ≫ C.iso.hom.app k =
      C.iso.hom.app j ≫ (stageBaseChangeDiagram B S hS i₀ D U₀ f₀).map g :=
  C.iso.hom.naturality g

/-- The projection of a chart to its own stage is natural in the stage. -/
theorem stageMap_naturality {j k : Over i₀} (g : j ⟶ k) :
    yoneda.map (C.siteDiagram.map g) ≫ C.stageMap k = C.stageMap j ≫ D.map g.left := by
  change yoneda.map (C.siteDiagram.map g) ≫
      C.iso.hom.app k ≫ stageBaseChangeFst B S hS i₀ D U₀ f₀ k =
    (C.iso.hom.app j ≫ stageBaseChangeFst B S hS i₀ D U₀ f₀ j) ≫ D.map g.left
  rw [← Category.assoc, C.siteDiagram_map_comp_iso_hom_app g, Category.assoc,
    stageBaseChangeDiagram_map_comp_fst, Category.assoc]

/-- The projection of a chart to the chosen scheme-valued point `U₀` of the base stage is natural
in the stage. -/
theorem baseMap_naturality {j k : Over i₀} (g : j ⟶ k) :
    yoneda.map (C.siteDiagram.map g) ≫ C.baseMap k = C.baseMap j := by
  change yoneda.map (C.siteDiagram.map g) ≫
      C.iso.hom.app k ≫ stageBaseChangeSnd B S hS i₀ D U₀ f₀ k =
    C.iso.hom.app j ≫ stageBaseChangeSnd B S hS i₀ D U₀ f₀ j
  rw [← Category.assoc, C.siteDiagram_map_comp_iso_hom_app g, Category.assoc,
    stageBaseChangeDiagram_map_comp_snd]

end AffineChartSystem

end Naturality

end Space

end AlgebraicGeometry

end
