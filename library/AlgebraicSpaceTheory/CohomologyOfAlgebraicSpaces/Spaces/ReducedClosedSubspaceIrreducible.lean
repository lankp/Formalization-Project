/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDevissageInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ImmersionPointsIrreducible
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SchemePointsNaturality
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
import Mathlib.AlgebraicGeometry.AlgClosed.Basic
import Preliminaries.Topology.Constructible.Homeomorph
import SchemeTheory.MorphismsOfSchemes.FinitePresentation.Constructible

/-!
# Reduced closed subspaces on irreducible sets

## References

* [Stacks Project, Tag 07US](https://stacks.math.columbia.edu/tag/07US)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The reduced closed subspace on an irreducible closed set is reduced and irreducible. -/
theorem isReducedIrreducible_reducedClosedSubspace (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (closed : IsClosed T) (irreducible : IsIrreducible T) :
    IsReducedIrreducible B S hS (reducedClosedSubspace B S hS X.1 X.2 T closed) := by
  have hWc := isClosedSubspace_reducedClosedSubspace B S hS X.1 X.2 T closed
  have hrange := range_pointsMap_ι_reducedClosedSubspace B S hS X.1 X.2 T closed
  refine ⟨hasEtaleLocalProperty_isReduced_reducedClosedSubspace B S hS X.1 X.2 T closed, ?_⟩
  have hpre := preirreducibleSpace_points_of_isPreirreducible_range_pointsMap B S hS X.2 _
    (isImmersion_of_isClosedImmersion B S hS hWc.2) (by rw [hrange]; exact irreducible.2)
  obtain ⟨x, hx⟩ := irreducible.1
  rw [← hrange] at hx
  obtain ⟨y, -⟩ := hx
  exact { toPreirreducibleSpace := hpre, toNonempty := ⟨y⟩ }

end AlgebraicGeometry.Space
