/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtaleChartOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import SchemeTheory.Descent.EtaleLocal.FromLocalAtSource
public import Preliminaries.Topology.Sober.Defs
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange

/-!
# Pointed étale charts and open subspaces of the source

An étale chart, at a point, of the restriction of a morphism `f` to an open subspace of its source
is an étale chart of `f` at the image of this point. So a property of `f` at a point does not change
when the source is replaced by an open neighbourhood.

## Main definitions

* `AlgebraicGeometry.Space.etaleChartAtPointOfOpenSubspace`: the chart of `f`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A pointed étale chart of the restriction of `f` to an open subspace `U`, as a pointed étale
chart of `f` at the image of the point. -/
noncomputable def etaleChartAtPointOfOpenSubspace
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (U : Subfunctor X)
    (hU : IsOpenSubspace B S hS U) (f : X ⟶ Y) {x' : points B S hS U.toFunctor}
    (c : EtaleChartAtPoint B S hS (U.ι ≫ f) x') :
    EtaleChartAtPoint B S hS f (pointsMap B S hS U.toFunctor U.ι x') :=
  have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).IsStableUnderComposition :=
    inverseImage_isStableUnderComposition B S hS etale_isStableUnderComposition.{u}
  have : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf.IsStableUnderComposition :=
    MorphismProperty.relative_isStableUnderComposition _
  { U := c.U
    V := c.V
    a := c.a ≫ U.ι
    b := c.b
    h := c.h
    a_etale := MorphismProperty.comp_mem _ c.a U.ι c.a_etale
      (presheaf_etale_of_isOpenImmersion B S hS hU.2)
    b_etale := c.b_etale
    comm := by simpa only [Category.assoc] using c.comm
    representative := c.representative
    point := c.point
    maps_to := by
      rw [pointsMap_comp]
      exact congrArg (pointsMap B S hS U.toFunctor U.ι) c.maps_to }

end AlgebraicGeometry.Space
