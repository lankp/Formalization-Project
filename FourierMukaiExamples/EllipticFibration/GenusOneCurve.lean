/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.Examples.EllipticFibration.Defs
import FourierMukai.Statements.Notions
import StacksFrontier.AlgebraicGeometry.Curves.ComplementaryCurve.BaseChangeDegree
import
    StacksFrontier.AlgebraicGeometry.Curves.GenusZeroPositiveDegree.ProjectiveLineCharacterization
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyFibres
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilyProper
import StacksFrontier.AlgebraicGeometry.Stacks.WeierstrassFamilySmooth
import StacksFrontier.AlgebraicGeometry.Variety.Curve.SmoothRelativeDimension
import StacksFrontier.AlgebraicGeometry.Variety.Geometrically.ProperGlobalSections
import StacksFrontier.AlgebraicGeometry.Variety.Smooth.GeometricallyRegularNormal

/-!
# Non-vacuity of `Elliptic.IsGenusOneCurve` (GL26 Reminder 11.2, `rem:elliptic_fibration`)

`isGenusOneCurve_curveXCubedMinusX`, `isGenusOneCurve_nonVacuity`: the plane cubic `y² = x³ - x`
over `ℚ` (the Weierstrass curve with
`a₁ = a₂ = a₃ = a₆ = 0`, `a₄ = -1`, discriminant `64`) is a proper, geometrically integral,
`1`-dimensional `ℚ`-scheme of genus one.

The proof uses AxiomMath's results on the Weierstrass family (`Weierstrass.isProper_projectionOf`,
`Weierstrass.smoothOfRelativeDimension_projectionOf`, `Weierstrass.genus_projectionOf`,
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

noncomputable section

open CategoryTheory AlgebraicGeometry AlgebraicGeometry.ModuliEllipticCurves

namespace FourierMukai.Examples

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
    FourierMukai.Examples.Elliptic.IsGenusOneCurve
      (Weierstrass.projectionOf curveXCubedMinusX) := by
  let π := Weierstrass.projectionOf curveXCubedMinusX
  have : SmoothOfRelativeDimension 1 π :=
    Weierstrass.smoothOfRelativeDimension_projectionOf curveXCubedMinusX isUnit_Δ_curveXCubedMinusX
  have : Smooth π := SmoothOfRelativeDimension.smooth 1 π
  have hnorm := isGeometricallyNormal_of_smooth π
  have hfin : letI : Algebra ℚ Γ(Weierstrass.projOf curveXCubedMinusX, ⊤) :=
      ((Scheme.ΓSpecIso (.of ℚ)).inv ≫ π.appTop).hom.toAlgebra
      Module.finrank ℚ Γ(Weierstrass.projOf curveXCubedMinusX, ⊤) = 1 :=
    (finrank_structureSheafCohomology_zero_eq_finrank_globalSections ℚ π).symm.trans
      (Weierstrass.finrank_structureSheafCohomology_projectionOf_zero curveXCubedMinusX)
  have hiso := isIso_globalSections_of_finrank_eq_one π hfin
  have hint : GeometricallyIntegral π :=
    ((isIso_globalSections_tfae_geometricallyConnected_irreducible_integral ℚ π hnorm).out 1 4).1
      hiso
  have : IsIntegral (Weierstrass.projOf curveXCubedMinusX) :=
    GeometricallyIntegral.isIntegral_of_subsingleton π
  exact ⟨hint, by exact_mod_cast topologicalKrullDim_eq_of_smoothOfRelativeDimension π 1,
    Weierstrass.genus_projectionOf curveXCubedMinusX⟩

/-- **Non-vacuity of `Elliptic.IsGenusOneCurve`** (GL26 Reminder 11.2, `rem:elliptic_fibration`):
there is a proper
geometrically integral `1`-dimensional scheme of genus one over a field, the plane cubic
`y² = x³ - x` over `ℚ` (`isGenusOneCurve_curveXCubedMinusX`). -/
theorem isGenusOneCurve_nonVacuity :
    ∃ (k : Type) (_ : Field k) (Z : Scheme.{0}) (π : Z ⟶ Spec (.of k)),
      IsProper π ∧ FourierMukai.Examples.Elliptic.IsGenusOneCurve π :=
  ⟨ℚ, inferInstance, _, Weierstrass.projectionOf curveXCubedMinusX, inferInstance,
    isGenusOneCurve_curveXCubedMinusX⟩

end FourierMukai.Examples
