/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageChartProjectionExt.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestriction

/-!
# The restrictions of a section of a direct image, by right Kan extension

## Main results

* `AlgebraicGeometry.Space.chartProjection_app_eq_ranChartCone_π`: for the direct image defined by
  right Kan extension, the restriction to an étale chart is a projection of the limit.
* `AlgebraicGeometry.Space.directImageChartProjection_app_apply`: the comparison with the direct
  image of sheaves.

## References

* [Stacks Project, Tag 03G1](https://stacks.math.columbia.edu/tag/03G1)
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The restriction of a section of the right Kan extension form of $f_*F$ to an étale chart over $X
\times_Y V$ is the projection of the limit over these charts. -/
theorem chartProjection_app_eq_ranChartCone_π (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (a : (smallEtaleDirectImageRan B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    (chartProjection B S hS f V j).app F a =
      (ranChartCone B S hS X F.obj (chartBaseChange B S hS f V)).π.app j a := by
  have h : ((((comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).counit.app F).hom).app
        j.right = ((comparisonFunctor B S hS X).op.ranCounit.app F.obj).app j.right := by
    rw [Functor.sheafAdjunctionCocontinuous_counit_app_hom, Functor.ranAdjunction_counit]
  change (((comparisonFunctor B S hS X).sheafAdjunctionCocontinuous (Type u)
        (SmallEtale.topology B S hS X.1) (SpacesEtale.topology B S hS X)).counit.app F).hom.app
      j.right
      (((comparisonFunctor B S hS X).op.ran.obj F.obj).map j.hom a) = _
  exact congrArg (fun φ ↦ φ (((comparisonFunctor B S hS X).op.ran.obj F.obj).map j.hom a)) h

/-- The restriction of a section of $f_*F$ to an étale chart is that of the corresponding section of
the right Kan extension form. -/
theorem directImageChartProjection_app_apply (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    (directImageChartProjection B S hS f V j).app F a =
      (chartProjection B S hS f V j).app F
        (((smallEtaleDirectImageRanIso B S hS f).hom.app F).hom.app (op V) a) := rfl

end AlgebraicGeometry.Space
