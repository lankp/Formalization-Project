/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReducedIdealSheafOfClosedSet.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseSchematicLocus
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingGeneratorOpenSubspace
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealGeometricStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import Preliminaries.MoreOnAlgebra.Fitting.Rank
public import SchemeTheory.Divisors.Groupoids.FittingIdealSheaf

/-!
# The reduced ideal sheaf of a closed subset

## Main definitions

* `AlgebraicGeometry.Space.reducedIdealSheaf`: the ideal sheaf of the reduced closed subspace on a
  closed set of points of an algebraic space.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_reducedIdealSheaf`: it is quasi-coherent.
* `AlgebraicGeometry.Space.idealZeroLocus_reducedIdealSheaf`: its zero locus is the closed set.

## References

* [Stacks Project, Tag 03IQ](https://stacks.math.columbia.edu/tag/03IQ)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite

universe u

attribute [local instance] AlgebraicGeometry.Space.pointTopology

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The reduced closed subspace on a closed set of points of an algebraic space. -/
def reducedClosedSubspaces (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) : ClosedSubspaces B S hS X.1 :=
  ⟨reducedClosedSubspace B S hS X.1 X.2 T hT,
    isClosedSubspace_reducedClosedSubspace B S hS X.1 X.2 T hT⟩

/-- The ideal sheaf of the reduced closed subspace on a closed set of points of an algebraic
space. -/
def reducedIdealSheaf (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) :
    (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule :=
  definingIdealSheaf B S hS X (reducedClosedSubspaces B S hS X T hT)

/-- The reduced ideal sheaf of a closed set of points is quasi-coherent. -/
theorem isQuasicoherentOnSite_reducedIdealSheaf (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) :
    (reducedIdealSheaf B S hS X T hT).toSheafOfModules.IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_definingIdealSheaf B S hS X (reducedClosedSubspaces B S hS X T hT)

/-- The zero locus of the reduced ideal sheaf of a closed set `T` of points is `T`. -/
theorem idealZeroLocus_reducedIdealSheaf (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) :
    idealZeroLocus B S hS X (reducedIdealSheaf B S hS X T hT) = T :=
  (range_pointsMap_ι_eq_idealZeroLocus B S hS X
    (reducedClosedSubspaces B S hS X T hT)).symm.trans
      (range_pointsMap_ι_reducedClosedSubspace B S hS X.1 X.2 T hT)

/-- Every closed set of points of an algebraic space is the zero locus of a quasi-coherent sheaf of
ideals. -/
theorem exists_isQuasicoherentOnSite_idealZeroLocus_eq (X : AlgebraicSpaces B S hS)
    (T : Set (points B S hS X.1)) (hT : IsClosed T) :
    ∃ I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule,
      I.toSheafOfModules.IsQuasicoherentOnSite ∧ idealZeroLocus B S hS X I = T :=
  ⟨reducedIdealSheaf B S hS X T hT, isQuasicoherentOnSite_reducedIdealSheaf B S hS X T hT,
    idealZeroLocus_reducedIdealSheaf B S hS X T hT⟩

end AlgebraicGeometry.Space
