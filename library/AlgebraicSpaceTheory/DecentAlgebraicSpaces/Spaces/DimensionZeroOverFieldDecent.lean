/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DimensionZeroOverFieldDecent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresFiniteDecent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionZeroOverField
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FieldFibreConditions
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteLocusBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyInjective.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.CompatibleEtaleCharts
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.FieldExtension
public import Preliminaries.SheavesOnSpaces.Skyscraper.Modules
public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalRing
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.BaseChange
public import SchemeTheory.PropertiesOfSchemes.Serre

/-!
# Decent algebraic spaces with finitely many points over a field

A decent algebraic space with finitely many points, locally of finite type over a scheme with at
most one point, is discrete.

## Main results

* `AlgebraicGeometry.discreteTopology_of_finite_of_locallyOfFiniteType`: the statement for schemes.
* `AlgebraicGeometry.Space.discreteTopology_points_of_finite_of_isDecentSpace`: the statement above
  (Stacks 0ACA, (1) implies (2)).

## References

* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 0ACA](https://stacks.math.columbia.edu/tag/0ACA)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- A scheme with finitely many points, locally of finite type over a scheme with at most one
point, is discrete. -/
theorem discreteTopology_of_finite_of_locallyOfFiniteType {U V : Scheme.{u}} (h : U ⟶ V)
    [Subsingleton V] [LocallyOfFiniteType h] [Finite U] : DiscreteTopology U :=
  have : JacobsonSpace (U : Type u) := LocallyOfFiniteType.jacobsonSpace h
  inferInstance

namespace Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {k : BigFppfOver B S hS}

/-- **Stacks 0ACA**, (1) implies (2) for a decent space.  Let `X` be a decent algebraic space,
locally of finite type over a scheme with at most one point.  If `|X|` is finite, then it is
discrete. -/
@[stacks 0ACA "(1) implies (2)"]
theorem discreteTopology_points_of_finite_of_isDecentSpace
    (hX : IsAlgebraicSpace B S hS X)
    (hk : Subsingleton ((BigFppfOver.toScheme B S hS).obj k)) (g : X ⟶ yoneda.obj k)
    (hg : IsLocallyOfFiniteType B S hS g) (hdec : IsDecentSpace B S hS X)
    (hfin : Finite (points B S hS X)) :
    DiscreteTopology (points B S hS X) := by
  refine discreteTopology_iff_isOpen_singleton.2 fun x ↦ ?_
  obtain ⟨W, b, hW, hb, w, rfl⟩ := exists_affine_etale_chart_at_point B S hS X hX x
  have : Finite (points B S hS (yoneda.obj W)) := Set.finite_univ_iff.1 <|
    Set.Finite.of_finite_fibers (pointsMap B S hS (yoneda.obj W) b) (Set.toFinite _) fun y _ ↦
      (hasFiniteChartFibersAtEveryPoint_of_isDecentSpace B S hS hdec y W hW b hb).inter_of_right _
  have : Finite ((BigFppfOver.toScheme B S hS).obj W) :=
    Finite.of_equiv _ (pointsEquivScheme B S hS W)
  have : LocallyOfFiniteType ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (b ≫ g))) :=
    hg W k b (𝟙 _) _ hb (presheaf_etale_id B S hS k)
      (by rw [Category.comp_id, yoneda.map_preimage])
  have := discreteTopology_of_finite_of_locallyOfFiniteType
    ((BigFppfOver.toScheme B S hS).map (yoneda.preimage (b ≫ g)))
  exact isOpen_singleton_pointsMap_of_discreteTopology B S hS b hb w

end Space

end AlgebraicGeometry

end
