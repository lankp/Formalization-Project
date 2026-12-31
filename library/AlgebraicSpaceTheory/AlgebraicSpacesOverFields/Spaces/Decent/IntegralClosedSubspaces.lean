/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/IntegralClosedSubspaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.QuasiAffineEtaleDescent
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.CodimensionZeroCriterion
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Different.Support.EtaleDiscreteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.Local
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.EpiOver
public import Preliminaries.ModulesOnSites.Sheaf.UnitFinitePresentationSite
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import SchemeTheory.Divisors.IdealEquality
public import SchemeTheory.Divisors.MoreMorphisms.RegularIdealSheaf.FlatBaseChange
public import SchemeTheory.Divisors.SequenceSpreadingOut
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.Affine.Over
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.Schemes.IdealSheafAffine
public import SchemeTheory.Schemes.ModuleSpecGammaAdditive

/-!
# Integral closed subspaces

## Main definitions

* `AlgebraicGeometry.Space.IntegralClosedSubspace`: an integral closed subspace of an algebraic
  space

## Main results

* `AlgebraicGeometry.Space.isClosed_range_pointsMap_integralClosedSubspace`,
  `AlgebraicGeometry.Space.isIrreducible_range_pointsMap_integralClosedSubspace`: its set of points
  is closed and irreducible

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 0AD4](https://stacks.math.columbia.edu/tag/0AD4)
* [Stacks Project, Tag 0ENF](https://stacks.math.columbia.edu/tag/0ENF)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### Integral closed subspaces -/

/-- An *integral closed subspace* of an algebraic space `X` is a closed subspace that is an integral
algebraic space. -/
@[ext, stacks 0ENF "(3): the integral closed subspaces of an algebraic space"]
structure IntegralClosedSubspace (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) where
  /-- The subfunctor of `X`. -/
  subspace : Subfunctor X
  /-- It is a closed subspace. -/
  isClosedSubspace : IsClosedSubspace B S hS subspace
  /-- It is integral. -/
  isIntegralSpace : IsIntegralSpace B S hS subspace.toFunctor

/-- The set of points of an integral closed subspace of `X` is closed in `|X|`. -/
theorem isClosed_range_pointsMap_integralClosedSubspace (hX : IsAlgebraicSpace B S hS X)
    (Z : IntegralClosedSubspace B S hS X) :
    IsClosed (Set.range (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι)) :=
  (isClosedImmersion_iff_isClosed_range_pointsMap B S hS hX Z.subspace.ι
    (isImmersion_of_isClosedImmersion B S hS Z.isClosedSubspace.2)).1 Z.isClosedSubspace.2

/-- The set of points of an integral closed subspace of `X` is irreducible in `|X|`. -/
theorem isIrreducible_range_pointsMap_integralClosedSubspace
    (Z : IntegralClosedSubspace B S hS X) :
    IsIrreducible (Set.range (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι)) := by
  have : IrreducibleSpace (points B S hS Z.subspace.toFunctor) := Z.isIntegralSpace.2.2
  have h := (IrreducibleSpace.isIrreducible_univ
      (points B S hS Z.subspace.toFunctor)).image
    (pointsMap B S hS Z.subspace.toFunctor Z.subspace.ι)
    (continuous_pointsMap B S hS Z.subspace.ι).continuousOn
  rwa [Set.image_univ] at h

end AlgebraicGeometry.Space
