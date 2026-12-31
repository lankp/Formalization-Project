/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.CategoryTheory.Limits.Final.Type
public import Preliminaries.Topology.Noetherian.Defs
public import Preliminaries.Topology.Noetherian.LocallyConnected
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence

/-!
# Open immersions of algebraic spaces on points

## Main results

* `DCAG.AlgebraicSpace.isOpenEmbedding_ptsMap_of_isOpenImmersion`: an open immersion is an
  open embedding on points.
* `DCAG.AlgebraicSpace.connectedSpace_pts_of_range_ptsMap_eq`: the source of an open
  immersion onto a connected component has a connected space of points.

## References

* [Stacks] The Stacks Project, Tag 03BZ.
-/

public section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X U : AlgebraicSpaces B S hS}
  {j : U ⟶ X}

/-- An open immersion is an open embedding on points. -/
theorem isOpenEmbedding_ptsMap_of_isOpenImmersion (hj : IsOpenImmersion B S hS j.hom) :
    Topology.IsOpenEmbedding (ptsMap j) :=
  have : Mono j.hom := mono_of_presheaf_isOpenImmersion hj
  .of_continuous_injective_isOpenMap (continuous_pointsMap B S hS j.hom)
    (pointsMap_injective_of_mono B S hS j.hom)
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS j.hom hj)

/-- The source of an open immersion onto a connected component has a connected space of points. -/
theorem connectedSpace_pts_of_range_ptsMap_eq (hj : IsOpenImmersion B S hS j.hom)
    {c : ConnectedComponents (Pts X)}
    (hc : Set.range (ptsMap j) = ConnectedComponents.mk ⁻¹' {c}) : ConnectedSpace (Pts U) := by
  have h : IsConnected (Set.range (ptsMap j)) :=
    hc ▸ isConnected_connectedComponentCarrier B S hS X.1 c
  have := isConnected_iff_connectedSpace.1 h
  exact (isOpenEmbedding_ptsMap_of_isOpenImmersion hj).isEmbedding.toHomeomorph.symm.surjective
    |>.connectedSpace (Homeomorph.continuous _)

end DCAG.AlgebraicSpace
