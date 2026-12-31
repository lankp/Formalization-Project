/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/Curve/SmoothRelativeDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.RegularLocalRing
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import SchemeTheory.Divisors.CartierAffineLocal.Basic
public import SchemeTheory.Divisors.EffectiveCartier.SumPullback
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.Divisors.RegularImmersion.FlatCartierFibre
public import SchemeTheory.Divisors.RegularImmersion.RelativeSum
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.FibreDegreeFinrank
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Smooth
public import SchemeTheory.MorphismsOfSchemes.Proper.SeparatedDescent
public import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.Smooth
public import SchemeTheory.PicardSchemesOfCurves.HilbertFunctor.ZariskiSheaf
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.DegreeOverField
public import SchemeTheory.PicardSchemesOfCurves.RelativeDivisor.SmoothCurve
public import SchemeTheory.PropertiesOfSchemes.RegularStalk
public import SchemeTheory.Varieties.Curve.DivisorDegree
public import SchemeTheory.Varieties.Defs.Dimension.ClosedPoint

/-!
# Smooth curves have relative dimension one

An irreducible scheme smooth of relative dimension `n` over a field has dimension `n`. A curve
over a field `k` that is smooth over `k` is smooth of relative dimension one.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_eq_of_smoothOfRelativeDimension`: the dimension of an
  irreducible scheme smooth of relative dimension `n` over a field.
* `AlgebraicGeometry.smoothOfRelativeDimension_one_of_isCurve`: the relative dimension of a smooth
  curve.

## References

* [Stacks Project, Tag 0A21](https://stacks.math.columbia.edu/tag/0A21)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- An irreducible scheme smooth of relative dimension `n` over a field has dimension `n`. -/
theorem topologicalKrullDim_eq_of_smoothOfRelativeDimension {k : Type u} [Field k]
    {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) (n : ℕ) [SmoothOfRelativeDimension n f]
    [IrreducibleSpace X] : topologicalKrullDim X = n := by
  have : Smooth f := SmoothOfRelativeDimension.smooth n f
  obtain ⟨x⟩ := (inferInstance : Nonempty X)
  rw [topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x,
    ← topologicalKrullDimAt_fiber_eq f x,
    fiberDimensionAt_eq_of_smoothOfRelativeDimension f n x]

/-- A curve over a field that is smooth over the field is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_one_of_isCurve (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsCurve k f] [Smooth f] : SmoothOfRelativeDimension 1 f := by
  refine DCAG.Smooth.smoothOfRelativeDimension_of_fiberDimensionAt_eq f 1 fun x ↦ ?_
  rw [topologicalKrullDimAt_fiber_eq,
    ← topologicalKrullDim_eq_topologicalKrullDimAt_of_irreducible k X f x,
    IsCurve.topologicalKrullDim_eq_one (k := k) (f := f), Nat.cast_one]

end AlgebraicGeometry
