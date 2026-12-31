/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusOne/WeierstrassCurveExists.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, texts, imports.
-/
module

public import SchemeTheory.AlgebraicCurves.GenusCurve.SmoothConnected
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Genus
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Smooth

/-!
# The plane cubic of an elliptic curve over a field is a curve

Let $k$ be a field.

## Main results

* `WeierstrassCurve.isCurve_planeCubicToSpec`: the plane cubic of an elliptic curve over $k$ is
  a curve over $k$.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace WeierstrassCurve

variable {k : Type u} [Field k] (C : WeierstrassCurve k) [C.IsElliptic]

/-- The plane cubic of an elliptic curve over a field is smooth of relative dimension one. -/
theorem smoothOfRelativeDimension_planeCubicToSpec_of_isElliptic :
    SmoothOfRelativeDimension 1 (planeCubicToSpec C) :=
  smoothOfRelativeDimension_planeCubicToSpec C C.isUnit_Δ

/-- **The plane cubic of an elliptic curve over a field is a curve.** -/
theorem isCurve_planeCubicToSpec : IsCurve k (planeCubicToSpec C) :=
  have := smoothOfRelativeDimension_planeCubicToSpec_of_isElliptic C
  isCurve_of_finrank_eq_one _ (finrank_structureSheafCohomology_planeCubicToSpec_zero C)

end WeierstrassCurve

end
