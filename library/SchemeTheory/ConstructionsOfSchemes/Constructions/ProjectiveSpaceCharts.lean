/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace

/-!
# The standard affine charts of projective space

The standard opens `D₊(Tᵢ)` cover `ℙⁿ_ℤ = Proj ℤ[T₀, …, Tₙ]`, and each is affine `n`-space over the
integers. Their inverse images cover `ℙⁿ_S` for every scheme `S`, and are affine if `S` is.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpace.standardOpen`: The standard open at the `i`-th homogeneous
  coordinate of projective `n`-space over a base scheme `S`: the inverse image of `D₊(Tᵢ) ⊆ ℙⁿ_ℤ`
  under the projection to the integral model.

## References

* [Stacks Project, Tag 01NG](https://stacks.math.columbia.edu/tag/01NG)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MvPolynomial

universe u

namespace AlgebraicGeometry.ProjectiveSpace

attribute [local instance] MvPolynomial.gradedAlgebra

variable (n : ℕ)

/-! ### The standard opens over an arbitrary base -/

variable (S : Scheme.{u})

/-- The standard open at the `i`-th homogeneous coordinate of projective `n`-space over a base
scheme `S`: the inverse image of `D₊(Tᵢ) ⊆ ℙⁿ_ℤ` under the projection to the integral model. -/
noncomputable def standardOpen (i : Fin (n + 1)) : (projectiveSpaceOver n S).Opens :=
  projectiveSpaceOver.toIntegralAtUniverse n S ⁻¹ᵁ
    Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (X i)

/-- Over an affine scheme `S`, the projection `ℙⁿ_S ⟶ ℙⁿ_ℤ` is affine. -/
instance isAffineHom_toIntegralAtUniverse [IsAffine S] :
    IsAffineHom (projectiveSpaceOver.toIntegralAtUniverse n S) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)))
    (isAffineHom_of_isAffine _)

end AlgebraicGeometry.ProjectiveSpace
