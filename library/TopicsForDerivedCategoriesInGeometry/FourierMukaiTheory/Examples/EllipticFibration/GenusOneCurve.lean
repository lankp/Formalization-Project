/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
public import SchemeTheory.AlgebraicCurves.ComplementaryCurve.BaseChangeDegree
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Basic
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Genus
public import SchemeTheory.AlgebraicCurves.PlaneCubic.Smooth
public import SchemeTheory.AlgebraicCurves.PlaneCurveSmooth
public import SchemeTheory.Varieties.Curve.SmoothRelativeDimension
public import SchemeTheory.Varieties.Geometrically.ProperGlobalSections
public import SchemeTheory.Varieties.Smooth.GeometricallyRegularNormal
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions

/-!
# Non-vacuity of `Elliptic.IsGenusOneCurve` (GL26 Reminder 11.2, `rem:elliptic_fibration`)

`isGenusOneCurve_curveXCubedMinusX`, `isGenusOneCurve_nonVacuity`: the plane cubic `y² = x³ - x`
over `ℚ` (the Weierstrass curve with
`a₁ = a₂ = a₃ = a₆ = 0`, `a₄ = -1`, discriminant `64`) is a proper, geometrically integral,
`1`-dimensional `ℚ`-scheme of genus one.

The proof uses AxiomMath's results on the Weierstrass family
(`WeierstrassCurve.isProper_planeCubicToSpec`,
`WeierstrassCurve.smoothOfRelativeDimension_planeCubicToSpec`,
`WeierstrassCurve.genus_planeCubicToSpec`,
Stacks 072S), `isGeometricallyNormal_of_smooth` (Stacks 056T) and
`isIso_globalSections_tfae_geometricallyConnected_irreducible_integral` (Stacks 0FD3).

## Main definitions

* `curveXCubedMinusX`: The Weierstrass curve `y² = x³ - x` over `ℚ`.

## Main results

* `isUnit_Δ_curveXCubedMinusX`: The discriminant of `y² = x³ - x` is `64`, a unit of `ℚ`.
* `isGenusOneCurve_curveXCubedMinusX`: `y² = x³ - x` is a genus-one curve over `ℚ` (GL26 Reminder
  11.2, `rem:elliptic_fibration`).
* `isGenusOneCurve_nonVacuity`: Non-vacuity of `Elliptic.IsGenusOneCurve` (GL26 Reminder 11.2,
  `rem:elliptic_fibration`).

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 056T, 072S, 0FD3.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace DCAG.Examples

/-- The Weierstrass curve `y² = x³ - x` over `ℚ`. -/
def curveXCubedMinusX : WeierstrassCurve ℚ := ⟨0, 0, 0, -1, 0⟩

/-- The discriminant of `y² = x³ - x` is `64`, a unit of `ℚ`. -/
theorem isUnit_Δ_curveXCubedMinusX : IsUnit curveXCubedMinusX.Δ := by
  rw [isUnit_iff_ne_zero]
  norm_num [curveXCubedMinusX, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]

/-- **`y² = x³ - x` is a genus-one curve over `ℚ`** (GL26 Reminder 11.2, `rem:elliptic_fibration`):
the projection of the plane cubic `y² = x³ - x` to `Spec ℚ` is geometrically integral, its source
has dimension one, and its genus is one (module docstring). -/
theorem isGenusOneCurve_curveXCubedMinusX :
    DCAG.Examples.Elliptic.IsGenusOneCurve
      (WeierstrassCurve.planeCubicToSpec curveXCubedMinusX) := by
  let π := WeierstrassCurve.planeCubicToSpec curveXCubedMinusX
  have : SmoothOfRelativeDimension 1 π :=
    WeierstrassCurve.smoothOfRelativeDimension_planeCubicToSpec curveXCubedMinusX
      isUnit_Δ_curveXCubedMinusX
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have hnorm := isGeometricallyNormal_of_smooth π
  have hfin : letI : Algebra ℚ Γ(WeierstrassCurve.planeCubic curveXCubedMinusX, ⊤) :=
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ π.appTop).hom.toAlgebra
      Module.finrank ℚ Γ(WeierstrassCurve.planeCubic curveXCubedMinusX, ⊤) = 1 :=
    (finrank_structureSheafCohomology_zero_eq_finrank_globalSections ℚ π).symm.trans
      (WeierstrassCurve.finrank_structureSheafCohomology_planeCubicToSpec_zero curveXCubedMinusX)
  have hiso := isIso_globalSections_of_finrank_eq_one π hfin
  have hint : GeometricallyIntegral π :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral ℚ π hnorm).out 1 4).1
      hiso
  have : IsIntegral (WeierstrassCurve.planeCubic curveXCubedMinusX) :=
    GeometricallyIntegral.isIntegral_of_subsingleton π
  exact ⟨hint, by exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension π 1,
    WeierstrassCurve.genus_planeCubicToSpec curveXCubedMinusX⟩

/-- **Non-vacuity of `Elliptic.IsGenusOneCurve`** (GL26 Reminder 11.2, `rem:elliptic_fibration`):
there is a proper
geometrically integral `1`-dimensional scheme of genus one over a field, the plane cubic
`y² = x³ - x` over `ℚ` (`isGenusOneCurve_curveXCubedMinusX`). -/
theorem isGenusOneCurve_nonVacuity :
    ∃ (k : Type) (_ : Field k) (Z : Scheme.{0}) (π : Z ⟶ Spec (.of k)),
      IsProper π ∧ DCAG.Examples.Elliptic.IsGenusOneCurve π :=
  ⟨ℚ, inferInstance, _, WeierstrassCurve.planeCubicToSpec curveXCubedMinusX, inferInstance,
    isGenusOneCurve_curveXCubedMinusX⟩

end DCAG.Examples
