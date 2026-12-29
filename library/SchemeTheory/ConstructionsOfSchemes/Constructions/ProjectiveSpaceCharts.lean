/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Constructions/ProjectiveSpaceCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveSpace.Dimension.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Away
public import Preliminaries.Tags.StacksAttribute

/-!
# The standard affine charts of projective space

Projective `n`-space over the integers is `Proj ℤ[T₀, …, Tₙ]` for the grading by total degree. It
is covered by the `n + 1` standard opens at the homogeneous coordinates,
`Pⁿ_ℤ = ⋃_i D₊(Tᵢ)`, and this file identifies each of them with affine `n`-space over the
integers.

The same `n + 1` opens are available over an arbitrary base scheme `S`, as the preimages of the
`D₊(Tᵢ)` under the projection `ℙⁿ_S ⟶ ℙⁿ_ℤ` of the base change defining `ℙⁿ_S`. They still cover
`ℙⁿ_S`, and over an affine base they are again affine: the projection to the integral model is
then the base change of an affine morphism, hence affine, so it pulls affine opens back to
affine opens. This exhibits `ℙⁿ_S` over an affine base as a scheme covered by `n + 1` affine
opens, which is what bounds its cohomological dimension.

## Main definitions

* `AlgebraicGeometry.ProjectiveSpace.standardOpen`: the standard open at a homogeneous
  coordinate of projective `n`-space over a base scheme.

## Implementation notes

The scheme `Proj ℤ[T₀, …, Tₙ]` is `AlgebraicGeometry.projectiveSpace n` by definition; the
statement is phrased with `AlgebraicGeometry.Proj` applied to
`MvPolynomial.homogeneousSubmodule (Fin (n + 1)) ℤ` so that `AlgebraicGeometry.Proj.basicOpen` and
the `Away` localizations apply to it without unfolding. As in
`SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpace`, the required `GradedAlgebra`
instance is `MvPolynomial.gradedAlgebra`, which is not a global instance and is supplied here as a
local one.

Both halves of the covering statement are already in this library in greater generality, so
nothing is reproved here. The covering itself is
`DCAG.ProjectiveSpace.iSup_basicOpen_X_eq_top`, stated for an arbitrary coefficient ring and an
arbitrary index type. The algebra of the chart is
`DCAG.AlgebraicGeometry.ProjPolyChart.chartEquiv`, which identifies the degree-zero homogeneous
localization `ℤ[T]_{(Tᵢ)}` with the polynomial ring on the affine coordinates `T_j / T_i`,
`j ≠ i`; all that happens here is the passage to schemes, by
`AlgebraicGeometry.Proj.basicOpenIsoSpec` and `AlgebraicGeometry.AffineSpace.SpecIso`, and the
reindexing of the affine coordinates by `Fin n` along `finSuccAboveEquiv`.

The index type of an `AlgebraicGeometry.AffineSpace` must live in the universe of the base scheme,
which pins the coefficient ring of the `AffineSpace`-spelled statement to universe zero; that is
no restriction for the tag, which is about the integers. The statement spelled with the spectrum
of a polynomial ring is kept at an arbitrary coefficient ring, because the universe-`u` model of
projective space is `Proj` of a polynomial ring over `ULift ℤ`, which is not `Proj` of a
polynomial ring over `ℤ`: the two live in different universes, so no isomorphism relates them and
the charts have to be available over both.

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
scheme `S`: the preimage of `D₊(Tᵢ) ⊆ ℙⁿ_ℤ` under the projection to the integral model. -/
public noncomputable def standardOpen (i : Fin (n + 1)) : (projectiveSpaceOver n S).Opens :=
  projectiveSpaceOver.toIntegralAtUniverse n S ⁻¹ᵁ
    Proj.basicOpen (homogeneousSubmodule (Fin (n + 1)) (ULift.{u} ℤ)) (X i)

/-- **Projective space over an affine base is affine over its integral model.** The projection
`ℙⁿ_S ⟶ ℙⁿ_ℤ` is the base change of the structure morphism `S ⟶ Spec ℤ` along the structure
morphism of the integral model, and an affine morphism stays affine under base change. -/
public instance isAffineHom_toIntegralAtUniverse [IsAffine S] :
    IsAffineHom (projectiveSpaceOver.toIntegralAtUniverse n S) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom)
    (IsPullback.of_hasPullback (terminal.from S)
      (terminal.from (projectiveSpaceAtUniverse.{u} n)))
    (isAffineHom_of_isAffine _)

end AlgebraicGeometry.ProjectiveSpace

end
