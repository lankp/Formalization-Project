/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.ModulesOnSites.Sheaf.SiteFiniteTypeBridge
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas

/-!
# Open subspaces of an algebraic space

The inclusion of the open subspace on an open set of points: an open immersion, flat, with that set
as its image.

## Main results

* `Openness.isOpenImmersion_openPointsSubspaceHom`: the inclusion of `openPointsSubspace` is an open
  immersion.
* `Openness.range_ptsMap_openPointsSubspaceHom`: `|openPointsSubspace B S hS X W hW| = W`.
* `Openness.isFlatHom_openPointsSubspaceHom`: the inclusion of `openPointsSubspace` is flat (an open
  immersion is étale).
-/

public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}
    (W : Set (Pts X)) (hW : IsOpen W)

namespace DCAG.Openness

/-- The inclusion of `openPointsSubspace` is an open immersion. -/
theorem isOpenImmersion_openPointsSubspaceHom :
    IsOpenImmersion B S hS (openPointsSubspaceHom B S hS _ W hW).hom :=
  (isOpenSubspace_openSubspaceOfPoints B S hS X.2 W hW).2

/-- `|openPointsSubspace B S hS X W hW| = W`. -/
theorem range_ptsMap_openPointsSubspaceHom :
    Set.range (ptsMap (openPointsSubspaceHom B S hS _ W hW)) = W :=
  range_pointsMap_ι_openSubspaceOfPoints B S hS W

/-- The inclusion of `openPointsSubspace` is flat (an open immersion is étale). -/
theorem isFlatHom_openPointsSubspaceHom : IsFlatHom (openPointsSubspaceHom B S hS _ W hW) :=
  isFlat_of_isEtale B S hS
    (isEtale_of_isOpenImmersion B S hS (isOpenImmersion_openPointsSubspaceHom W hW))

end DCAG.Openness
