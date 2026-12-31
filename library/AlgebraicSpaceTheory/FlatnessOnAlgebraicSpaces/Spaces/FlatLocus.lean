/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatFiniteTypeModuleLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointEmbedding
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import SchemeTheory.MoreOnFlatness.FiniteTypeII.ModuleFlatLocus

/-!
# The flat locus of a module on an algebraic space

Let `f : X ⟶ Y` be a morphism of algebraic spaces and `F` a module on `X`.  This file defines the
set of points of `X` at which `F` is flat over `Y`, through étale charts of `f`.

## Main definitions

* `AlgebraicGeometry.Space.pointOfEtaleChart`: the point of `X` given by a point of a scheme étale
  over `X`.
* `AlgebraicGeometry.Space.chartModule`: the restriction of a module on `X` to a scheme étale over
  `X`.
* `AlgebraicGeometry.Space.IsQuasicoherentOnCharts`, `AlgebraicGeometry.Space.IsFiniteTypeOnCharts`:
  the modules whose restrictions to all étale charts are quasi-coherent, or of finite type.
* `AlgebraicGeometry.Space.flatLocus`: the points of `X` at which a module is flat over `Y`.

## Main results

* `AlgebraicGeometry.Space.locallyOfFinitePresentation_chartDiagram`: the charts of a morphism
  locally of finite presentation are locally of finite presentation.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 05VU, 05VV, 0DLR
-/

@[expose] public section

open CategoryTheory DCAG.Divisors

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Points of an étale chart -/

/-- The point of an algebraic space `X` given by a point of a scheme étale over `X`. -/
noncomputable def pointOfEtaleChart {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : SmallEtale B S hS X)
    (u : etaleChartScheme B S hS U) : points B S hS X :=
  pointsMap B S hS (yoneda.obj U.obj.left) U.obj.hom
    ((pointsEquivScheme B S hS U.obj.left).symm u)

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Restriction to étale charts -/

/-- The restriction of a module on an algebraic space `X` to a scheme étale over `X`. -/
noncomputable abbrev chartModule (hX : IsAlgebraicSpace B S hS X)
    (F : Modules.{u, u} B S hS X hX) (U : SmallEtale B S hS X) :
    (etaleChartScheme B S hS U).Modules :=
  restrictToChart B S hS hX F U

/-- A module on an algebraic space is quasi-coherent on charts if its restriction to every scheme
étale over the space is quasi-coherent. -/
abbrev IsQuasicoherentOnCharts (hX : IsAlgebraicSpace B S hS X)
    (F : Modules.{u, u} B S hS X hX) : Prop :=
  ∀ U : SmallEtale B S hS X, (chartModule B S hS hX F U).IsQuasicoherent

/-- A module on an algebraic space is of finite type on charts if its restriction to every scheme
étale over the space is of finite type. -/
abbrev IsFiniteTypeOnCharts (hX : IsAlgebraicSpace B S hS X)
    (F : Modules.{u, u} B S hS X hX) : Prop :=
  ∀ U : SmallEtale B S hS X, (chartModule B S hS hX F U).IsFiniteType

/-! ### The flat locus -/

/-- The flat locus on an étale chart `U ⟶ V` of `f : X ⟶ Y`: the points of `U` at which the
restriction of `F` is flat over `V`. -/
noncomputable abbrev chartFlatLocus (hX : IsAlgebraicSpace B S hS X) {f : X ⟶ Y}
    (F : Modules.{u, u} B S hS X hX) (d : ChartDiagram B S hS X Y f) :
    Set (etaleChartScheme B S hS d.U) :=
  _root_.AlgebraicGeometry.flatLocus ((BigFppfOver.toScheme B S hS).map d.g)
    (chartModule B S hS hX F d.U)

/-- The morphism of schemes `U ⟶ V` in an étale chart of a morphism locally of finite presentation
is locally of finite presentation. -/
theorem locallyOfFinitePresentation_chartDiagram {f : X ⟶ Y}
    (hf : IsLocallyOfFinitePresentation B S hS f) (d : ChartDiagram B S hS X Y f) :
    LocallyOfFinitePresentation ((BigFppfOver.toScheme B S hS).map d.g) :=
  hf d.U.obj.left d.V.obj.left d.U.obj.hom d.V.obj.hom d.g d.U.property d.V.property
    d.comm.symm

/-- The flat locus of a module `F` on `X` for a morphism `f : X ⟶ Y` of algebraic spaces: the points
of `X` that are the image of a point `u` of `U`, for some étale chart `U ⟶ V` of `f`, such that the
restriction of `F` to `U` is flat over `V` at `u`.  For quasi-coherent `F` it is the set `U` of
[Stacks, Tag 0DLR]. -/
@[stacks 0DLR "the locus U of the statement"]
noncomputable def flatLocus (hX : IsAlgebraicSpace B S hS X) (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X hX) : Set (points B S hS X) :=
  {x | ∃ (d : ChartDiagram B S hS X Y f) (u : etaleChartScheme B S hS d.U),
    pointOfEtaleChart B S hS d.U u = x ∧ u ∈ chartFlatLocus B S hS hX F d}

end AlgebraicGeometry.Space

end
