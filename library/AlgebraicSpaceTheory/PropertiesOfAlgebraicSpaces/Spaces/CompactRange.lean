/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpectralPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; split in two; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiCompactPointSpace
public import Mathlib.CategoryTheory.Subfunctor.Basic
public import Mathlib.Data.Set.Image
public import Mathlib.Data.Set.Operations
public import Mathlib.Topology.Compactness.Compact
public import Mathlib.Topology.Defs.Filter
public import Mathlib.Topology.Defs.Induced

/-!
# Quasi-compactness from a compact set of points
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Topology

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An open subspace of an algebraic space over `S` whose set of points is a compact subset of the
ambient point space is quasi-compact: the inclusion is an open embedding on points, so the point
space of the subspace is compact, and an algebraic space with compact point space is quasi-compact
(`AlgebraicGeometry.Space.isQuasiCompactSpace_iff_compactSpace_points`). -/
theorem isQuasiCompactSpace_of_isCompact_range
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    {G : Subfunctor X} (hG : IsOpenSubspace B S hS G)
    (hcompact : IsCompact (Set.range (pointsMap B S hS G.toFunctor G.ι))) :
    IsQuasiCompactSpace B S hS G.toFunctor := by
  have hembed : IsOpenEmbedding (pointsMap B S hS G.toFunctor G.ι) :=
    isOpenEmbedding_iff_continuous_injective_isOpenMap.2
      ⟨continuous_pointsMap B S hS G.ι, pointsMap_injective_of_mono B S hS G.ι,
        isOpenMap_pointsMap_of_isEtale B S hS G.ι hG.1 hX (isEtale_ι_of_isOpenSubspace hG)⟩
  refine (isQuasiCompactSpace_iff_compactSpace_points B S hS G.toFunctor hG.1).mpr
    (isCompact_univ_iff.mp (hembed.isEmbedding.isCompact_iff.mpr ?_))
  simpa only [Set.image_univ] using hcompact

end AlgebraicGeometry.Space

end
