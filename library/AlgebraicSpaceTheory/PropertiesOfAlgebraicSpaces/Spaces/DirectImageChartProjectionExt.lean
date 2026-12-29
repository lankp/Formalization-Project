/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageChartProjectionExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageChartProjection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence

/-!
# A section of a direct image is determined by its chart projections

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S`. The sections of the direct
image `f_*F` of a sheaf of sets on the small étale site of `X` over an étale scheme chart `V` of
`Y` are a limit over the étale scheme charts of `X` above `X ×_Y V`, and
`AlgebraicGeometry.Space.directImageChartProjection` is the projection to one of them. These
projections are jointly injective, and so two morphisms of sheaves of rings into a direct image
are equal as soon as they agree chart by chart.

## Main results

* `AlgebraicGeometry.Space.chartProjection_app_eq_ranChartCone_π`: the chart projection of the
  right Kan extension form is the projection of the limit cone of chart sections, at an arbitrary
  sheaf of sets.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1), the comparison of the
  two étale sites.
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2), part (1), the direct
  image.
* [Stacks Project, Tag 03G3](https://stacks.math.columbia.edu/tag/03G3), maps of sections on
  charts.
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8), the structure map.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-! ### Joint injectivity of the chart projections -/

/-- **The chart projection of the right Kan extension form of the direct image is the projection
of the limit cone of chart sections**, at an arbitrary sheaf of sets. -/
theorem chartProjection_app_eq_ranChartCone_π (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (a : (smallEtaleDirectImageRan B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    (chartProjection B S hS f V j).app F a =
      (ranChartCone B S hS X F.obj (chartBaseChange B S hS f V)).π.app j a := by
  have h : (((comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).counit.app F).hom =
      (comparisonFunctor B S hS X).op.ranCounit.app F.obj := by
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit]
  change (((comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).counit.app F).hom.app
      j.right
      (((comparisonFunctor B S hS X).op.ran.obj F.obj).map j.hom a) = _
  rw [h]
  rfl

/-- The chart projection of `AlgebraicGeometry.Space.smallEtaleDirectImage` is the comparison of
the two forms of the direct image followed by the chart projection of the Kan extension form. -/
theorem directImageChartProjection_app_apply (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    (directImageChartProjection B S hS f V j).app F a =
      (chartProjection B S hS f V j).app F
        (((smallEtaleDirectImageRanIso B S hS f).hom.app F).hom.app (op V) a) := rfl

end AlgebraicGeometry.Space

end
