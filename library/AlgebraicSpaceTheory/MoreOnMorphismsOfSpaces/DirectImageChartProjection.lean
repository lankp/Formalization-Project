/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Thickenings/ThickeningSharpChartLiftRefine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DirectImageRestrictionRan
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleImageData

/-!
# The projections of a direct image to charts

Let `f : X ⟶ Y` be a morphism of algebraic spaces, `V` an étale chart of `Y` and `F` a sheaf on `X`.
A section of `f_*F` over `V` has a value in the sections of `F` over each étale chart of `X` over
`X ×_Y V`.

## Main results

* `directImageChartProjection_index_comp`: these values are compatible with restriction.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {X Y : AlgebraicSpaces B S hS}

/-- The projection of a direct image to a chart is the projection of its right Kan extension. -/
private theorem directImageChartProjection_app_eq_ranChartCone_π (f : X ⟶ Y)
    (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    (directImageChartProjection B S hS f V j).app F a =
      (ranChartCone B S hS X F.obj (chartBaseChange B S hS f V)).π.app j
        (((smallEtaleDirectImageRanIso B S hS f).hom.app F).hom.app (op V) a) :=
  (directImageChartProjection_app_apply B S hS f V j F a).trans
    (chartProjection_app_eq_ranChartCone_π B S hS f V j F _)

/-- The projections of a section of a direct image to the charts of `X` over `X ×_Y V` are
compatible with restriction. -/
theorem directImageChartProjection_index_comp (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    {j j' : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op}
    (φ : j ⟶ j') (F : Sheaf (SmallEtale.topology B S hS X.1) (Type u))
    (a : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    F.obj.map φ.right ((directImageChartProjection B S hS f V j).app F a) =
      (directImageChartProjection B S hS f V j').app F a := by
  rw [directImageChartProjection_app_eq_ranChartCone_π,
    directImageChartProjection_app_eq_ranChartCone_π]
  exact ranChartCone_π_comp B S hS X F.obj (chartBaseChange B S hS f V) φ _

end AlgebraicGeometry.Space
