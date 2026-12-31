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
# The Jacobian criterion for a hypersurface in projective space

Let `k` be a field, let `F ∈ k[T₀, …, Tₙ]` be homogeneous of degree `d` and let
`i : Z ⟶ ℙⁿ_k` be a closed immersion whose ideal sheaf is the zero scheme of the section of
`𝒪(d)` attached to `F`. If `F` and its partial derivatives `∂F/∂T₀, …, ∂F/∂Tₙ` have no common zero
in `ℙⁿ_k` — in the algebraic form used here: for every `j` some power of `Tⱼ` lies in the ideal
they generate — then `Z` is smooth over `k`.

On the standard chart `D₊(Tⱼ)` the subscheme is the affine hypersurface `k[Y₁, …, Yₙ] ⧸ (f)`,
with `f = F(Tⱼ = 1)` the dehomogenization. Dehomogenization commutes with the partial derivatives
in the remaining variables, `∂f/∂Y_a = (∂F/∂T_{j.succAbove a})(Tⱼ = 1)`, and Euler's identity
`∑ᵢ Tᵢ ∂F/∂Tᵢ = d F` dehomogenizes to

`(∂F/∂Tⱼ)(Tⱼ = 1) = d f - ∑_a Y_a ∂f/∂Y_a`,

so the dehomogenization of every element of `(F, ∂F/∂T₀, …, ∂F/∂Tₙ)` lies in
`(f, ∂f/∂Y₁, …, ∂f/∂Yₙ)`. The dehomogenization of `Tⱼ ^ N` is `1`, so the latter ideal is the unit
ideal, and the affine Jacobian criterion `DCAG.AffineHypersurface.smooth_quotient_of_span_eq_top`
applies on each chart. No hypothesis on the characteristic of `k` is needed: Euler's identity is
used only in the direction above, which holds for every `d`.

## References

* [Stacks Project, Tag 00TE](https://stacks.math.columbia.edu/tag/00TE)
* [Stacks Project, Tag 01V5](https://stacks.math.columbia.edu/tag/01V5)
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
