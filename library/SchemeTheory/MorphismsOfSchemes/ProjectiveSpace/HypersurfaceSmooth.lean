/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProjectiveSpace/HypersurfaceSmooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.RingTheory.MvPolynomial.EulerIdentity
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import SchemeTheory.Divisors.ProjIdealSheaf.Basic
public import SchemeTheory.AlgebraicCurves.ProjectiveChart.HypersurfaceFinitePresentation
public import Mathlib.RingTheory.Smooth.Locus
public import Mathlib.RingTheory.TensorProduct.Basic
public import Preliminaries.CommutativeAlgebra.MvPolynomial.HypersurfaceDimension
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.RelativeConormal

/-!
# Dehomogenization of the variables

The dehomogenization `DCAG.ProjectiveChart.dehomCoeff R j` of polynomials in `T₀, …, Tₙ` at `Tⱼ`
sends `Tⱼ` to `1` and the other variables to the variables `Y₁, …, Yₙ` of the chart.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory MvPolynomial
open AlgebraicGeometry.ProjectiveSpectrum.Proj (twistingSheafModule degreeSection)
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading projToSpecCoeff)

namespace DCAG.ProjectiveChart

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

section Dehomogenization

variable (R : Type u) [CommRing R] {n : ℕ}

/-- Dehomogenization at `Tⱼ` sends `Tⱼ` to `1`. -/
theorem dehomCoeff_X_self (j : Fin (n + 1)) : dehomCoeff R j (X j) = 1 := by
  simp [dehomCoeff_eq_aeval]

/-- Dehomogenization at `Tⱼ` sends `T_{j.succAbove a}` to `Y_a`. -/
theorem dehomCoeff_X_succAbove (j : Fin (n + 1)) (a : Fin n) :
    dehomCoeff R j (X (j.succAbove a)) = X a := by
  simp [dehomCoeff_eq_aeval]

end Dehomogenization

end DCAG.ProjectiveChart

end
