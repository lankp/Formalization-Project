/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/FittingIdeals/RelativeDifferentialsStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Morphisms.Differentials.FiniteType
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSectionsAffineOpen
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic

/-!
# The stalk of a Fitting ideal sheaf of the relative differentials

Let `f : X ⟶ S` be locally of finite type, let `Spec A = U ⊆ X` and `Spec R = V ⊆ S` be affine
opens with `f(U) ⊆ V`, and let `x ∈ U`. The stalk at `x` of the `r`-th Fitting ideal sheaf of
`Ω_{X/S}` is the image in `𝒪_{X,x}` of the `r`-th Fitting ideal of the module `Ω_{A/R}`.

## Main definitions

* `AlgebraicGeometry.sectionsRelativeDifferentialsEquiv`: the sections of `Ω_{X/S}` over an
  affine open `Spec A = U` lying over `Spec R = V`, identified with `Ω_{A/R}`.

## References

* [Stacks Project, Tag 0C3D](https://stacks.math.columbia.edu/tag/0C3D)
* [Stacks Project, Tag 0C3F](https://stacks.math.columbia.edu/tag/0C3F)
* [Stacks Project, Tag 01UT](https://stacks.math.columbia.edu/tag/01UT)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The sections of the sheaf of relative differentials over an affine open `Spec A = U` lying
over an affine open `Spec R = V` are the module of differentials `Ω_{A/R}`. -/
noncomputable def sectionsRelativeDifferentialsEquiv {X S : Scheme.{u}} (f : X ⟶ S)
    {U : X.Opens} (hU : IsAffineOpen U) {V : S.Opens} (hV : IsAffineOpen V)
    (hUV : U ≤ f ⁻¹ᵁ V) :
    letI := DCAG.Smooth.algebraAppLE f hUV
    Γ(Scheme.Hom.relativeDifferentials f, U) ≃ₗ[Γ(X, U)] Ω[Γ(X, U)⁄Γ(S, V)] :=
  let := DCAG.Smooth.algebraAppLE f hUV
  (sectionsLinearEquivOfIso (Scheme.Hom.cotangentSheafIso f) U).trans
    (DCAG.Smooth.cotangentSectionsEquiv f hU hV hUV).symm

end AlgebraicGeometry

end
