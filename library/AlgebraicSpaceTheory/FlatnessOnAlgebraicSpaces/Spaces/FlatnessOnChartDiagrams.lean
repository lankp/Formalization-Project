/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatFiniteTypeModuleFibre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPointEquiv

/-!
# Flatness of a module on étale charts

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `F` a quasi-coherent module on `X`.  Whether
`F` is flat over `Y` at a point of `X` can be tested on every étale chart of `f` through the point.

## Main results

* `AlgebraicGeometry.Space.isFlatOverAtOnChartDiagram_iff_mem_flatLocus`: the statement above.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 05VU, 05VV
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of a chart -/

/-- A point of a scheme étale over `X` lies above the point of `X` that it gives. -/
theorem chartPoint_pointOfEtaleChart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (U : SmallEtale B S hS X) (u : etaleChartScheme B S hS U) :
    ChartPoint B S hS U.obj.left U.obj.hom u (pointOfEtaleChart B S hS U u) := by
  have h := chartPoint_pointsToScheme B S hS U.obj.left U.obj.hom
    ((pointsEquivScheme B S hS U.obj.left).symm u)
  have hu : pointsToScheme B S hS U.obj.left
      ((pointsEquivScheme B S hS U.obj.left).symm u) = u :=
    (pointsEquivScheme B S hS U.obj.left).apply_symm_apply u
  rwa [hu] at h

/-! ### Flatness on a chart -/

variable {X Y : AlgebraicSpaces B S hS}

/-- Let `F` be a quasi-coherent module on `X`, let `U ⟶ V` be an étale chart of `f : X ⟶ Y`, and let
`u` be a point of `U` above the geometric point `x̄`.  The restriction of `F` to `U` is flat over
`V` at `u` if and only if the stalk of `F` at `x̄` is flat over the étale local ring of `Y`. -/
private theorem isFlatOverAtOnChartDiagram_iff_of_chartPoint (f : X ⟶ Y)
    (Fm : Modules.{u, u} B S hS X.1 X.2) [Fm.IsQuasicoherentOnSite]
    (xbar : GeometricPoint B S hS X.1) (d : ChartDiagram B S hS X.1 Y.1 f.hom)
    (u : etaleChartScheme B S hS d.U)
    (hcp : ChartPoint B S hS d.U.obj.left d.U.obj.hom u xbar.image) :
    IsFlatOverAtOnChartDiagram B S hS X.2 Fm d u ↔
      IsFlatOverAtGeometricPoint B S hS f Fm xbar := by
  obtain ⟨q, hq, hqu⟩ := exists_chartLift_of_chartPoint B S hS X.2 xbar d.U u hcp
  subst hqu
  exact isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS f Fm
    ⟨d.U, q, hq⟩ d.V d.g d.comm

/-- Let `F` be a quasi-coherent module on `X`, let `U ⟶ V` be an étale chart of a morphism `f : X ⟶
Y`, and let `u` be a point of `U`. The restriction of `F` to `U` is flat over `V` at `u` if and only
if the image of `u` in `X` lies in the flat locus of `F`. For flatness over a point does not depend
on the chart ([Stacks, Tag 05VU]). -/
theorem isFlatOverAtOnChartDiagram_iff_mem_flatLocus (f : X ⟶ Y)
    (Fm : Modules.{u, u} B S hS X.1 X.2) [Fm.IsQuasicoherentOnSite]
    (d : ChartDiagram B S hS X.1 Y.1 f.hom) (u : etaleChartScheme B S hS d.U) :
    IsFlatOverAtOnChartDiagram B S hS X.2 Fm d u ↔
      pointOfEtaleChart B S hS d.U u ∈ flatLocus B S hS X.2 f.hom Fm := by
  obtain ⟨xbar, hxbar⟩ :=
    exists_geometricRepresentative B S hS X.1 (pointOfEtaleChart B S hS d.U u)
  have hcp : ChartPoint B S hS d.U.obj.left d.U.obj.hom u xbar.image := by
    rw [hxbar]
    exact chartPoint_pointOfEtaleChart B S hS d.U u
  refine ⟨fun hu ↦ ⟨d, u, rfl, hu⟩, ?_⟩
  rintro ⟨d', u', hd', hu'⟩
  have hcp' : ChartPoint B S hS d'.U.obj.left d'.U.obj.hom u' xbar.image := by
    rw [hxbar, ← hd']
    exact chartPoint_pointOfEtaleChart B S hS d'.U u'
  refine (isFlatOverAtOnChartDiagram_iff_of_chartPoint B S hS f Fm xbar d u hcp).2 ?_
  exact (isFlatOverAtOnChartDiagram_iff_of_chartPoint B S hS f Fm xbar d' u' hcp').1 hu'

end AlgebraicGeometry.Space

end
