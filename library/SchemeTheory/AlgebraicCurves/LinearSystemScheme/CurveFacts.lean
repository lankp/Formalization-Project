/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/LinearSystemScheme/CurveFacts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.PicardSchemesOfCurves.HilbertSchemeSmoothness
public import Mathlib.AlgebraicGeometry.Geometrically.Irreducible
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.LocalAtTarget
public import SchemeTheory.LimitsOfSchemes.LimitFibreDimensionBound.Basic
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint
public import SchemeTheory.Varieties.Defs.Dimension.Specialization
public import Mathlib.RingTheory.PrincipalIdealDomain
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AlgClosedField
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.RankComp
public import SchemeTheory.MorphismsOfSchemes.Flat.Descent
public import SchemeTheory.PicardSchemesOfCurves.HilbertAbelMap
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctorSeparated
public import SchemeTheory.PicardSchemesOfCurves.HilbertSymmetricPower
public import SchemeTheory.MorphismsOfSchemes.ProperLimitStage.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import SchemeTheory.Varieties.Curve.Defs
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import SchemeTheory.Varieties.FindingAffineOpens.CommonAffineOpenOfDimensionOnePointsFiniteComponents
public import SchemeTheory.Varieties.Smooth.GeometricallyReducedFibres
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.SmoothSupportSpecialization
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeProper
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import SchemeTheory.Varieties.Geometrically.IrreducibleSeparablyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
public import SchemeTheory.PicardSchemesOfCurves.DivisorsOnSmoothCurves
public import SchemeTheory.Varieties.Defs.Product
public import SchemeTheory.Varieties.Defs.Projective

/-!
# Standing facts about a smooth projective curve over an algebraically closed field

Let `X` be a smooth projective curve over an algebraically closed field `k`, with structure
morphism `f : X ⟶ Spec k`. This file records the properties of `f` that the scheme structure
on a complete linear system uses: `f` is geometrically integral. Smoothness of relative
dimension one is `DCAG.Hilbert.smoothOfRelativeDimension_one_of_isCurve`.

## Main results

* `DCAG.LinearSystemScheme.geometricallyIntegral`: `f` is geometrically integral.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

namespace DCAG.LinearSystemScheme

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- A variety over an algebraically closed field is geometrically integral. -/
theorem geometricallyIntegral [IsAlgClosed k] [IsVariety k f] : GeometricallyIntegral f := by
  have : GeometricallyIrreducible f :=
    geometricallyIrreducible_of_irreducibleSpace_of_isSepClosed k X f
  have : GeometricallyReduced f := geometricallyReduced_of_isReduced f
  exact GeometricallyIntegral.of_geometricallyReduced_of_geometricallyIrreducible f

end DCAG.LinearSystemScheme

end
