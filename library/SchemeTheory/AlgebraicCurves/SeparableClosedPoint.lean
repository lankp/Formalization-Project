/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/SeparableClosedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; without the declarations that this
library does not need; docstrings and proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.HigherDirectImage.StructureSheaf
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FaithfullyFlatDescent
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Homotopy
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import SchemeTheory.AlgebraicCurves.GenusCurve.RiemannRoch
public import SchemeTheory.AlgebraicCurves.PlaneCurveGenus
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality
public import SchemeTheory.Divisors.FlatBaseChange
public import SchemeTheory.Divisors.KoszulRegularIdealSheaf.Algebra
public import SchemeTheory.Divisors.KoszulRegularSmoothCover
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalFibre
public import SchemeTheory.MorphismsOfSchemes.DiagonalConormal.AffineDiagonal
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.Varieties.Curve.PullbackDegree
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.Geometrically.RegularSmooth
public import SchemeTheory.Varieties.NumericalIntersections.FiniteDominant
public import SchemeTheory.Varieties.ProjectiveCurve.Basic
public import SchemeTheory.Varieties.ProjectiveSpace.SmoothProjectiveVariety
public import SchemeTheory.Varieties.Smooth.GeometricallyRegularNormal
public import SchemeTheory.Varieties.Smooth.RegularStalk

/-!
# The projective line is normal

The projective line over a field is smooth over a normal scheme, hence normal.

## Main results

* `AlgebraicGeometry.isNormal_projectiveSpaceOver_one`: $\mathbb{P}^1_k$ is normal.

## References

* [Stacks Project, Tag 033C](https://stacks.math.columbia.edu/tag/033C)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The projective line over a field is normal. -/
theorem isNormal_projectiveSpaceOver_one (k : Type u) [Field k] :
    IsNormal (projectiveSpaceOver 1 (Spec (.of k))) := by
  have : IsNormal (Spec (CommRingCat.of k)) := isNormal_spec_of_isIntegrallyClosed k
  exact isNormal_of_smooth (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k))

end AlgebraicGeometry
