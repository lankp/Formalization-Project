/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveUnitDegree/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; proofs, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.PowerPresentationSequences
public import Preliminaries.SheavesOfModules.InvertiblePullbackFlat.SectionGenerator
public import SchemeTheory.Divisors.NormAmple.Nonvanishing
public import SchemeTheory.Divisors.NormInvertible.TensorPowerGenerator
public import SchemeTheory.Varieties.AmpleCurve.Basic
public import SchemeTheory.Varieties.ClosedCoverGlue.Sections
public import SchemeTheory.Varieties.Curve.Degree
public import SchemeTheory.Varieties.ProjectiveCurve.Basic

/-!
# The dimension of the projective line

The projective line over a field has dimension at most one.

## Main results

* `AlgebraicGeometry.topologicalKrullDim_le_one_projectiveSpaceOver_one`: the bound for the
  dimension.

## References

* [Stacks Project, Tag 0AYR](https://stacks.math.columbia.edu/tag/0AYR)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The projective line over a field has dimension at most one. -/
theorem topologicalKrullDim_le_one_projectiveSpaceOver_one (k : Type u) [Field k] :
    topologicalKrullDim (projectiveSpaceOver 1 (Spec (.of k))) ≤ 1 :=
  (isCurve_projectiveSpaceOver_one k).topologicalKrullDim_eq_one.le

end AlgebraicGeometry

end
