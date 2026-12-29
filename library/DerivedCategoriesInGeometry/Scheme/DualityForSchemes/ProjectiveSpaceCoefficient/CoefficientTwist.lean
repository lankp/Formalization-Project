/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProjectiveSpaceCoefficient/CoefficientTwist.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.ProjectiveSpace.HyperplaneTwistSequence
public import SchemeTheory.MorphismsOfSchemes.ProjectiveSpace.AmpleTwistingSheaf
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.DerivedPullback09US

/-!
# The coefficient twists on projective space

For a commutative ring `R` and `n ≥ 0`, write `p : ℙⁿ_R = Proj R[T₀, …, Tₙ] ⟶ Spec R`. This file
sets up the functor `M ↦ p^*M~ ⊗ 𝒪(d)` from `R`-modules to `𝒪_{ℙⁿ_R}`-modules and records that it
is exact and a left adjoint: `M~` is exact in `M`, `p` is flat (it is smooth), and tensoring with
the invertible module `𝒪(d)` is an equivalence.

These are the coefficient sheaves of the computation of the twisted inverse image of
`ℙⁿ_R ⟶ Spec R` with coefficients, [Stacks, Tag 0A9W] at `p^*M~(-n-1)[n]`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open DCAG.AlgebraicGeometry.ProjPolyChart
open DCAG.AlgebraicGeometry.HyperplaneTwistSequence DCAG.Ample

universe u

attribute [local instance] MvPolynomial.gradedAlgebra

namespace DCAG.Duality.ProjCoeff

variable (R : Type u) [CommRing R] (n : ℕ)

/-- Projective space `ℙⁿ_R = Proj R[T₀, …, Tₙ]`. -/
abbrev P : Scheme.{u} := AlgebraicGeometry.Proj (polyGrading R n)

/-- The twisting sheaf `𝒪(d)` on `ℙⁿ_R`. -/
abbrev O (d : ℤ) : (P R n).Modules := ProjectiveSpectrum.Proj.twistingSheaf (polyGrading R n) d

/-- The twisting sheaf `𝒪(d)` is invertible. -/
instance (d : ℤ) : IsInvertibleModule (P R n) (O R n d) := inferInstance

/-- `p : ℙⁿ_R ⟶ Spec R` is flat, being smooth. -/
instance : Flat (projToSpecCoeff R n) := by
  have := smooth_projToSpecCoeff R n
  infer_instance

end DCAG.Duality.ProjCoeff
