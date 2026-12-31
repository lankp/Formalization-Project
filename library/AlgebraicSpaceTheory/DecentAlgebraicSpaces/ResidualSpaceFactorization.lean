/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Decent/ResidualSpaceFactorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.AffineEtaleAtlasQuasiSeparated
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenImmersionSurjectiveOnPointsIso
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.BoundedPointFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiniteSchemeFiltration.Strata
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ResidualSpaceAt
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelationFibers
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EmptyOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartFinitePoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteFlatQuotientSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SetTheory.Coverings
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.Descent.SchemeProperty.UniversallyInjective
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MoreOnMorphisms.LocusOpen
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.EtaleUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.Proper.QuasiSeparated
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# The residual space at a point with a monomorphic representative

A monomorphism from the spectrum of a field to an algebraic space `X` that represents a point `x`
is a residual space of `X` at `x`.

## Main results

* `AlgebraicGeometry.Space.isResidualSpaceAt_fieldMorphism_of_mono`: the statement above.

## References

* [Stacks Project, Tag 06R0](https://stacks.math.columbia.edu/tag/06R0)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A field-valued point `p` of an algebraic space `X` that represents `x` and is a monomorphism
exhibits the spectrum of its field as a residual space of `X` at `x`. -/
@[stacks 0H1T "the residual space at the point is the spectrum of the field of hypothesis (3)"]
theorem isResidualSpaceAt_fieldMorphism_of_mono
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (x : points B S hS X)
    (p : FieldValuedPoint B S hS X) (hpx : p.class B S hS X = x)
    (hmono : Mono (fieldMorphism B S hS X p)) :
    IsResidualSpaceAt B S hS X x (fieldMorphism B S hS X p) := by
  have hsub := subsingleton_points_yoneda_siteObject B S hS p
  refine ⟨isAlgebraicSpace_yoneda B S hS _, hmono,
    hasEtaleLocalProperty_of_representable B S hS _ _ _ (Iso.refl _)
      (inferInstanceAs (IsReduced (Spec (.of p.carrier)))),
    hasEtaleLocalProperty_of_representable B S hS _ _ _ (Iso.refl _)
      (inferInstanceAs (IsLocallyNoetherian (Spec (.of p.carrier)))),
    ⟨(p.tautological B S hS).class B S hS _⟩, hsub, fun z ↦ ?_⟩
  rw [Subsingleton.elim z ((p.tautological B S hS).class B S hS _),
    FieldValuedPoint.pointsMap_class_tautological, hpx]

end AlgebraicGeometry.Space

end
