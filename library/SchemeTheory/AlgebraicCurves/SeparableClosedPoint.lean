/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/SeparableClosedPoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.RingTheory.Flat.TorsionFree
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.Geometrically.Regular
public import Preliminaries.CommutativeAlgebra.GeometricallyRegular.FaithfullyFlatDescent
public import SchemeTheory.Varieties.Geometrically.RegularSmooth
public import Mathlib.Topology.JacobsonSpace
public import Preliminaries.Topology.Dimension.DimensionLEOne
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.Varieties.Curve.PullbackDegree
public import SchemeTheory.MorphismsOfSchemes.QuasiFinite.FunctionFieldDegree
public import SchemeTheory.AlgebraicCurves.UniformizerDifferential
public import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
public import SchemeTheory.MorphismsOfSchemes.Smooth.AtPoint
public import SchemeTheory.Varieties.Defs.Dimension.Trdeg
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.Algebra.Field.ULift
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.FieldTheory.Finite.GaloisField
public import Mathlib.FieldTheory.Perfect
public import Preliminaries.MoreOnAlgebra.KaehlerDifferential.CartierEquality
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Preliminaries.MoreOnAlgebra.PBasis
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Basic
public import SchemeTheory.Varieties.Defs.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Mathlib.FieldTheory.IsPerfectClosure
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Mathlib.Data.List.TFAE
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Varieties.Geometrically.ReducedGenericPoints
public import Preliminaries.CommutativeAlgebra.FormallySmooth.Field
public import SchemeTheory.Varieties.Smooth.Regular
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import SchemeTheory.AlgebraicCurves.GenusCurve.CohomologyComparison
public import SchemeTheory.ConstructionsOfSchemes.ProjEulerSequence.ZeroTwist
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Comparison
public import SchemeTheory.CohomologyOfSchemes.SerreComputation
public import SchemeTheory.AlgebraicCurves.GenusCurve.RiemannRoch
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import SchemeTheory.Varieties.Curve.SectionDegree
public import Preliminaries.CohomologyOfSheaves.CechToCohomology.AffineCovering
public import SchemeTheory.AlgebraicCurves.PlaneCurveGenus
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.Varieties.EulerCharIso.SchemeIso
public import Preliminaries.CohomologyOfSheaves.Perfect.ProperFlatFamily.UniversalDirectImage
public import SchemeTheory.Divisors.KoszulRegularSmoothCover
public import SchemeTheory.Divisors.ProjChartKernel.Basic
public import SchemeTheory.CohomologyOfSchemes.ProjCoherentCohomologyFinite.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.CohomologyOfSchemes.CoefficientScalars
public import SchemeTheory.CohomologyOfSchemes.GlobalFunctions
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceChartRatio.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpaceSections.GradedNaturality
public import SchemeTheory.PropertiesOfSchemes.PullbackInvertible.Basic
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.Smooth.GeometricallyRegularNormal
public import SchemeTheory.Varieties.Smooth.RegularStalk
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleCompare
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Mathlib.FieldTheory.Minpoly.MinpolyDiv
public import Mathlib.FieldTheory.Separable
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.ValuationRing
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import Preliminaries.SheavesOfModules.Divisors.Reflexive.ConstantRank
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.NormalFibre
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.Sheaf
public import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.StandardAffineChart
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.ProjectiveSpaceMorphism
public import SchemeTheory.Varieties.ProjectiveCurve.Basic
public import SchemeTheory.Varieties.ProjectiveSpace.SmoothProjectiveVariety
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import SchemeTheory.Varieties.NumericalIntersections.FiniteDominant
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Closed points of small degree from a morphism to the projective line

Let `X` be a proper curve over a field `k` and `φ : X ⟶ 𝐏¹_k` a nonconstant morphism over `k`.
Then `φ` is finite and flat, hence finite locally free of rank `deg(X/𝐏¹_k)`, so every point of
`X` over a rational point of `𝐏¹_k` is a closed point whose residue field has degree at most
`deg(X/𝐏¹_k)` over `k`. Such a point has a separable residue field when `k` is perfect, or when
`φ` is étale at it; over an infinite field the image of a nonempty open on which `φ` is étale
contains a rational point. These are the steps of [Stacks, Tag 0CD4] that turn a morphism to
`𝐏¹_k` of degree at most `2g - 2` into a closed point with separable residue field of degree at
most `2g - 2`.

## Implementation notes

The residue field `κ(x)` is a `k`-algebra through the structure morphism followed by evaluation
at `x`, the convention of `AlgebraicGeometry.isClosed_singleton_of_module_finite_residueField`. A
rational point of `𝐏¹_k` is a section of the structure morphism; the degree of its residue field
is computed by `AlgebraicGeometry.isClosed_and_finrank_residueField_of_section`.

## References

* [Stacks Project, Tag 0CD4](https://stacks.math.columbia.edu/tag/0CD4)
* [Stacks Project, Tag 0CCK](https://stacks.math.columbia.edu/tag/0CCK)
* [Stacks Project, Tag 0CCL](https://stacks.math.columbia.edu/tag/0CCL)
* [Stacks Project, Tag 02KB](https://stacks.math.columbia.edu/tag/02KB)
* [Stacks Project, Tag 0CC2](https://stacks.math.columbia.edu/tag/0CC2)
* [Stacks Project, Tag 03J5](https://stacks.math.columbia.edu/tag/03J5)
* [Stacks Project, Tag 02GL](https://stacks.math.columbia.edu/tag/02GL)
* [Stacks Project, Tag 0BY9](https://stacks.math.columbia.edu/tag/0BY9)
-/

@[expose] public noncomputable section

open CategoryTheory Limits

universe u

namespace AlgebraicGeometry

variable {k : Type u} [Field k] {X Y : Scheme.{u}} (πX : X ⟶ Spec (.of k))
  (πY : Y ⟶ Spec (.of k)) [IsCurve k πX] [IsCurve k πY] [IsProper πX] [IsProper πY]

/-! ### Closed points of small degree from a morphism to the projective line -/

attribute [local instance] isCurve_projectiveSpaceOver_one

/-- The projective line over a field is normal: it is smooth over the normal scheme `Spec k`. -/
theorem isNormal_projectiveSpaceOver_one (k : Type u) [Field k] :
    IsNormal (projectiveSpaceOver 1 (Spec (.of k))) := by
  have : IsNormal (Spec (CommRingCat.of k)) := isNormal_spec_of_isIntegrallyClosed k
  exact isNormal_of_smooth (projectiveSpaceOver 1 (Spec (.of k)) ↘ Spec (.of k))

end AlgebraicGeometry
