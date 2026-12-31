/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DirectImageChartProjection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The restrictions of a section of a direct image to étale charts

Let $f \colon X \to Y$ be a morphism of algebraic spaces, $V$ an étale chart of $Y$ and $U$ an étale
chart of $X$ over $X \times_Y V$. A section of $f_*F$ over $V$ has a restriction to $U$, a section
of $F$.

## Main definitions

* `AlgebraicGeometry.Space.directImageChartProjection`: the restriction, natural in the sheaf $F$.

## Main results

* `AlgebraicGeometry.Space.directImageChartProjection_structureSharpSet`: for a function $b$ on $V$,
  the restriction of its image in $f_*\mathcal O_X$ is the pullback of $b$ to $U$.

## References

* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Sheaves.ToposPullback

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The restriction of the sections of $f_*F$ over an étale chart $V$ of $Y$ to an étale chart of
$X$ over $X \times_Y V$, natural in the sheaf of sets $F$. -/
noncomputable def directImageChartProjection (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op) :
    smallEtaleDirectImage B S hS f ⋙
        Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V) ⟶
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS X.1) j.right :=
  Functor.whiskerRight (smallEtaleDirectImageRanIso B S hS f).hom
      (Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)) ≫
    chartProjection B S hS f V j

/-- The restriction to an étale chart over $X \times_Y V$ commutes with the direct image of a
morphism of sheaves. -/
theorem directImageChartProjection_map (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    {F F' : Sheaf (SmallEtale.topology B S hS X.1) (Type u)} (ψ : F ⟶ F')
    (z : (smallEtaleDirectImage B S hS f ⋙
      Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).obj F) :
    (directImageChartProjection B S hS f V j).app F'
        ((smallEtaleDirectImage B S hS f ⋙
          Sheaf.sectionsFunctor (SmallEtale.topology B S hS Y.1) (op V)).map ψ z) =
      ψ.hom.app j.right ((directImageChartProjection B S hS f V j).app F z) :=
  Functor.natTrans_app_map_apply (directImageChartProjection B S hS f V j) ψ z

/-- For a function $b$ on $V$, the restriction of its image in $f_*\mathcal O_X$ to an étale chart
over $X \times_Y V$ is the pullback of $b$. -/
theorem directImageChartProjection_structureSharpSet (f : X ⟶ Y) (V : SmallEtale B S hS Y.1)
    (j : StructuredArrow (op (chartBaseChange B S hS f V)) (comparisonFunctor B S hS X).op)
    (b : (structureSetSheaf B S hS Y).obj.obj (op V)) :
    (directImageChartProjection B S hS f V j).app (structureSetSheaf B S hS X)
        ((structureSharpSet B S hS f).hom.app (op V) b) =
      chartPullback B S hS f V j b := by
  have hsharp : (structureSharpSet B S hS f).hom.app (op V) b =
      ((smallEtaleDirectImageRanIso B S hS f).inv.app
          (structureSetSheaf B S hS X)).hom.app (op V) (structureMapApp B S hS f V b) :=
    rfl
  have hcancel : ((smallEtaleDirectImageRanIso B S hS f).hom.app
        (structureSetSheaf B S hS X)).hom.app (op V)
        (((smallEtaleDirectImageRanIso B S hS f).inv.app
          (structureSetSheaf B S hS X)).hom.app (op V) (structureMapApp B S hS f V b)) =
      structureMapApp B S hS f V b :=
    Sheaf.hom_congr_app_apply
      (((smallEtaleDirectImageRanIso B S hS f).app
        (structureSetSheaf B S hS X)).inv_hom_id) (op V) _
  change (chartProjection B S hS f V j).app (structureSetSheaf B S hS X)
      (((smallEtaleDirectImageRanIso B S hS f).hom.app
        (structureSetSheaf B S hS X)).hom.app (op V)
        ((structureSharpSet B S hS f).hom.app (op V) b)) = _
  rw [hsharp, hcancel]
  exact chartProjection_structureMapApp B S hS f V j b

end AlgebraicGeometry.Space
