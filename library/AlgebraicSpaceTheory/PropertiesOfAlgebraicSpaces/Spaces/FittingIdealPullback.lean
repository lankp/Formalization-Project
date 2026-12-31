/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FittingIdealPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleCompIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModuleImageData
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Pullback of functions and modules along diagrams of charts

A chart diagram over a morphism `f : X ⟶ Y` of algebraic spaces is a morphism `U ⟶ V` over `f` from
an étale chart of `X` to one of `Y`.

## Main definitions

* `AlgebraicGeometry.Space.chartDiagramRestrict`, `AlgebraicGeometry.Space.chartDiagramAlgebra`: the
  ring map from the functions on `V` to those on `U`, and the algebra that it defines.
* `AlgebraicGeometry.Space.IsCartesianOnAffineChartDiagrams`: for affine charts the sections of
  `f^* G` over `U` are the base change of the sections of `G` over `V`.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- The pullback of functions along a chart diagram over `f : X ⟶ Y`, as a ring homomorphism. -/
abbrev chartDiagramRestrict (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    chartRing B S hS Y.1 Y.2 d.V →+* chartRing B S hS X.1 X.2 d.U :=
  (chartDiagramPullback B S hS f d).hom

/-- For a chart diagram `U ⟶ V`, the functions on `U` as an algebra over the functions on `V`. -/
@[instance_reducible]
def chartDiagramAlgebra (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    Algebra (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 d.U) :=
  (chartDiagramRestrict B S hS f d).toAlgebra

/-- The structure map of `chartDiagramAlgebra` is `chartDiagramRestrict`. -/
theorem chartDiagramAlgebra_algebraMap (f : X ⟶ Y)
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) :
    letI := chartDiagramAlgebra B S hS f d
    algebraMap (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 d.U) =
      chartDiagramRestrict B S hS f d := rfl

/-- For every chart diagram `U ⟶ V` of affine charts over `f`, the sections of `f^* G` over `U` are
isomorphic to the base change of the sections of `G` over `V`. -/
def IsCartesianOnAffineChartDiagrams (f : X ⟶ Y) (G : Modules.{u, u} B S hS Y.1 Y.2) : Prop :=
  ∀ d : ChartDiagram B S hS X.1 Y.1 f.hom,
    IsAffine ((SmallEtale.toOver B S hS X.1 ⋙ BigFppfOver.toScheme B S hS).obj d.U) →
    IsAffine ((SmallEtale.toOver B S hS Y.1 ⋙ BigFppfOver.toScheme B S hS).obj d.V) →
      letI := chartDiagramAlgebra B S hS f d
      Nonempty (TensorProduct (chartRing B S hS Y.1 Y.2 d.V) (chartRing B S hS X.1 X.2 d.U)
          (G.val.obj (op d.V)) ≃ₗ[chartRing B S hS X.1 X.2 d.U]
        (((modulePullback B S hS f).obj G).val.obj (op d.U)))

end AlgebraicGeometry.Space
