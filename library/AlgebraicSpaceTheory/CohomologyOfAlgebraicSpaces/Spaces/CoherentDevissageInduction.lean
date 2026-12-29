/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CoherentDevissageInduction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageHigherRank
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiSeparatedTfae03KM
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteOverAlgClosedFieldConstant
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace

/-!
# The induction principle for coherent modules on a Noetherian algebraic space

Stacks 07US: a property of coherent modules on a Noetherian algebraic space `X` which is closed
under extensions and holds for every direct image `i_*I` of a quasi-coherent sheaf of ideals on a
reduced closed subspace `i : Z → X` with `|Z|` irreducible holds for every coherent module.

As stated in the source the lemma fails when `|X|` is empty: the property that never holds then
satisfies both hypotheses, the second one vacuously, and fails for the zero module.  The
statement below adds the alternative "`X` has a point, or the property holds for zero modules",
which is automatic when `X` has a point.

## Main results

* `AlgebraicGeometry.Space.isReducedIrreducible_reducedClosedSubspace`: the reduced closed
  subspace on an irreducible closed set of points is reduced with irreducible space of points.

## References

* [Stacks Project, Tag 07US](https://stacks.math.columbia.edu/tag/07US)
* [Stacks Project, Tag 07UR](https://stacks.math.columbia.edu/tag/07UR)
* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Reduced closed subspaces with irreducible space of points -/

/-- The reduced closed subspace on an irreducible closed set of points is reduced with
irreducible space of points. -/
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

end
