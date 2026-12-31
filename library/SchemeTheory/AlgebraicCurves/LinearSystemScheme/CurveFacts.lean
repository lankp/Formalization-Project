/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/LinearSystemScheme/CurveFacts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.Varieties.Defs.Dimension.Specialization
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Separated
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.SymmetricPower
public import SchemeTheory.MorphismsOfSchemes.ProperLimitStage.Basic
public import SchemeTheory.Varieties.FindingAffineOpens.CommonAffineOpenOfDimensionOnePointsFiniteComponents
public import SchemeTheory.RelativeCycles.SmoothSupportSpecialization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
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
