/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleLocusOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatFiniteTypeModuleLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPointEquiv
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Openness of the flat locus of a module of finite presentation

Let `f : X ⟶ Y` be a morphism of algebraic spaces over a scheme `S` of a big fppf site which is
locally of finite presentation and let `F` be an `𝒪_X`-module which is quasi-coherent and of
finite presentation on every étale scheme chart. Then the set of points of `|X|` at which `F` is
flat over `Y` is open.

The flat locus is `AlgebraicGeometry.Space.flatLocus`, the union over the commuting squares of
étale scheme charts of `f` of the images of the flat loci of the source charts. A point lies in
it exactly when the geometric stalk of `F` at a geometric point over it is flat over the étale
local ring of the target, so the locus does not depend on the charts used to test it. On a
single commuting square of charts the flat locus is open by
`AlgebraicGeometry.isOpen_setOf_flatOverAt`, and an étale chart is an open map on points.

## Main results

* `AlgebraicGeometry.Space.isOpen_flatLocus_of_isFinitePresentationOnCharts`: the flat locus is
  open.
* `AlgebraicGeometry.Space.mem_flatLocus_iff_isFlatOverAtGeometricPoint` and
  `AlgebraicGeometry.Space.flatLocus_eq_setOf_forall_isFlatOverAtGeometricPoint`: the flat locus
  is the set of points over which the geometric stalks are flat.
* `AlgebraicGeometry.Space.chartPoint_iff_pointOfEtaleChart_eq`: a point of an étale scheme chart
  lies over a point of the space, in the sense of `AlgebraicGeometry.Space.ChartPoint`, exactly
  when the point of the space it determines is that point.

## References

* [Stacks Project, Tag 05WV](https://stacks.math.columbia.edu/tag/05WV)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
* [Stacks Project, Tag 0399](https://stacks.math.columbia.edu/tag/0399)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Openness of the flat locus -/

/-- Membership of the flat locus, spelled out: a point of the source lies in it when some
commuting square of étale scheme charts has a point of its source chart above that point at
which the restricted module is flat over the target chart. -/
theorem mem_flatLocus_iff (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X hX) (x : points B S hS X) :
    x ∈ flatLocus B S hS hX f F ↔
      ∃ (d : ChartDiagram B S hS X Y f) (u : etaleChartScheme B S hS d.U),
        pointOfEtaleChart B S hS d.U u = x ∧ u ∈ chartFlatLocus B S hS hX F d :=
  Iff.rfl

/-! ### The locus through condition (2) of Stacks 05VU -/

/-- A point of an étale scheme chart lies over a point of the algebraic space, in the sense of
`AlgebraicGeometry.Space.ChartPoint`, exactly when the point of the space it determines is that
point. -/
theorem chartPoint_iff_pointOfEtaleChart_eq (U : SmallEtale B S hS X)
    (u : etaleChartScheme B S hS U) (x : points B S hS X) :
    ChartPoint B S hS U.obj.left U.obj.hom u x ↔ pointOfEtaleChart B S hS U u = x := by
  constructor
  · rintro ⟨p, hpu, hpx⟩
    have hsymm : (pointsEquivScheme B S hS U.obj.left).symm u =
        p.class B S hS (yoneda.obj U.obj.left) := by
      refine (Equiv.symm_apply_eq _).mpr ?_
      rw [← hpu]
      exact (pointsToScheme_class B S hS U.obj.left p).symm
    change pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom
      ((pointsEquivScheme B S hS U.obj.left).symm u) = x
    rw [hsymm]
    exact hpx
  · rintro rfl
    have hu : pointsToScheme B S hS U.obj.left
        ((pointsEquivScheme B S hS U.obj.left).symm u) = u :=
      (pointsEquivScheme B S hS U.obj.left).apply_symm_apply u
    have hcp := chartPoint_pointsToScheme B S hS U.obj.left U.obj.hom
      ((pointsEquivScheme B S hS U.obj.left).symm u)
    rw [hu] at hcp
    exact hcp

variable {Xs Ys : AlgebraicSpaces B S hS}

/-- The image point of a geometric point lies in the flat locus exactly when the geometric stalk
of the module there is flat over the étale local ring of the target. -/
theorem mem_flatLocus_iff_isFlatOverAtGeometricPoint (f : Xs ⟶ Ys)
    (F : Modules.{u, u} B S hS Xs.1 Xs.2) [F.IsQuasicoherentOnSite]
    (xbar : GeometricPoint B S hS Xs.1) :
    xbar.image ∈ flatLocus B S hS Xs.2 f.hom F ↔
      IsFlatOverAtGeometricPoint B S hS f F xbar := by
  rw [mem_flatLocus_iff,
    ← isFlatOverAt_exists_chartDiagram_iff_isFlatOverAtGeometricPoint B S hS f F xbar]
  exact exists₂_congr fun d u =>
    and_congr_left' (chartPoint_iff_pointOfEtaleChart_eq B S hS d.U u xbar.image).symm

end AlgebraicGeometry.Space

end
