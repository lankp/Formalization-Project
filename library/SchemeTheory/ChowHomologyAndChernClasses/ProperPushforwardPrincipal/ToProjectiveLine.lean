/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/ProperPushforwardPrincipal/ToProjectiveLine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Dominant
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import SchemeTheory.Varieties.AmpleDimensionOne.Basic
public import SchemeTheory.Varieties.CurveLocalRing.Basic
public import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Closure.ImmersionImage
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.AlgebraicGeometry.ValuativeCriterion
public import Mathlib.RingTheory.Valuation.ValuationRing
public import SchemeTheory.MorphismsOfSchemes.Valuative.GermInjective
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import Mathlib.RingTheory.KrullDimension.Field
public import Mathlib.RingTheory.KrullDimension.Polynomial
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Varieties.Curve.Defs
public import Preliminaries.Topology.Dimension.LocalKrullDim

/-!
# A nonconstant rational function on a curve as a morphism to the projective line

Let `k` be a field and let `X` be an integral scheme over `k` of topological dimension one. On a
dense affine open `U` of `X` there is a dominant morphism `U ⟶ ℙ¹_k` over `k`, attached to a
nonconstant regular function on `U`: a nonzero non-unit `s ∈ Γ(U, 𝒪)` is transcendental over
`k`, so `k[T] ⟶ Γ(U, 𝒪)`, `T ↦ s`, is injective, and `U ≅ Spec Γ(U, 𝒪) ⟶ Spec k[T]` followed by
the first chart of `ℙ¹_k` is dominant. When `X` is a normal proper curve this partial map extends
([Stacks, Tag 0BXZ]) to a proper dominant morphism `X ⟶ ℙ¹_k` over `k`.

## Main results

* `AlgebraicGeometry.isDominant_Spec_map_of_injective` — an injective map of domains induces a
  dominant morphism of spectra.

## Implementation notes

Morphisms into an affine scheme are handled through `AlgebraicGeometry.Scheme.toSpecΓ` rather
than through `AlgebraicGeometry.IsAffineOpen.isoSpec`: every morphism `g : W ⟶ Spec R` factors as
`W.toSpecΓ ≫ Spec.map ρ` with `ρ = (ΓSpecIso R).inv ≫ g.appTop`.

## References

* [Stacks Project, Tag 0CC1](https://stacks.math.columbia.edu/tag/0CC1)
* [Stacks Project, Tag 01JE](https://stacks.math.columbia.edu/tag/01JE)
* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 0BXZ](https://stacks.math.columbia.edu/tag/0BXZ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- **An injective map of domains induces a dominant morphism of spectra.** -/
theorem isDominant_Spec_map_of_injective {R S : CommRingCat.{u}} [IsDomain R] [IsDomain S]
    (φ : R ⟶ S) (hφ : Function.Injective φ.hom) : IsDominant (Spec.map φ) := by
  refine ((tfae_isDominant_of_isIntegral (Spec.map φ)).out 1 2).mpr ?_
  rw [genericPoint_eq_bot_of_affine R, genericPoint_eq_bot_of_affine S]
  refine PrimeSpectrum.ext ?_
  change Ideal.comap φ.hom (⊥ : PrimeSpectrum S).asIdeal = (⊥ : PrimeSpectrum R).asIdeal
  ext x
  change φ.hom x ∈ (⊥ : Ideal S) ↔ x ∈ (⊥ : Ideal R)
  simp [map_eq_zero_iff _ hφ]

end AlgebraicGeometry

end
