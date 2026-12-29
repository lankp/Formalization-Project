/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RelativeNormalizationAlgebraCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraOverHomEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageSectionsGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleDenseSubsite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralClosureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralUniversallyClosed
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.NormalizationInUniversalProperty

/-!
# The universal property of a relative normalization, read off its algebra

Let `f : Y ⟶ X` be a morphism of algebraic spaces over `S`, let `𝒪'` be the integral closure of
`𝒪_X` in `f_* 𝒪_Y`, and let `f = ν ∘ f'` be a factorization of `f` through a morphism
`ν : X' ⟶ X` which is affine and integral.  Suppose that `ν_* 𝒪_{X'}` is identified with `𝒪'`
in such a way that the map `ν_* 𝒪_{X'} ⟶ f_* 𝒪_Y` induced by `f'` becomes the inclusion
`𝒪' ⊂ f_* 𝒪_Y`.  This file proves that the factorization then has the universal property of
Stacks 0823: every factorization `f = π ∘ g` through an integral morphism `π : Z ⟶ X` of
algebraic spaces receives a unique `h : X' ⟶ Z` with `h ∘ f' = g` and `π ∘ h = ν`.

This is the source's proof of property (2) of Stacks 0823, with the relative spectrum of
Stacks 081V replaced by the mapping property the argument actually uses: a morphism over `X`
into an algebraic space affine over `X` is the same thing as a map of direct-image algebras in
the other direction (`AlgebraicGeometry.Space.overHomEquivPushforwardAlgebraHom`).

## Main results

* `AlgebraicGeometry.Space.isIntegral_pushforwardAlgebra_of_isIntegralHom`: the direct-image
  algebra of an integral morphism is integral.

## Implementation notes

**The proof is the source's.**  The algebra `ℬ = π_* 𝒪_Z` of a test object is integral, so the
map `χ : ℬ ⟶ f_* 𝒪_Y` induced by `g` factors through `𝒪'`, uniquely
(`AlgebraicGeometry.Space.AlgebraSheaf.existsUnique_hom_integralClosureSheaf`, the step the
source performs with Stacks 0820).  Composing with the identification `𝒪' ≅ ν_* 𝒪_{X'}` gives a
map `ℬ ⟶ ν_* 𝒪_{X'}`, which is induced by a morphism `h : X' ⟶ Z` over `X` because `ν` is
affine, hence representable.  The equation `h ∘ f' = g` holds after direct image, by
contravariant functoriality of `f ↦ f_* 𝒪`, and direct image is faithful on morphisms into `Z`;
and any other `h'` induces a factorization of `χ` through `𝒪'`, which is the first one by
uniqueness, so `h' = h` by faithfulness again.  Nothing is chosen except `h` itself, which is
pinned down by its direct-image map.

## References

* [Stacks Project, Tag 0823](https://stacks.math.columbia.edu/tag/0823)
* [Stacks Project, Tag 0820](https://stacks.math.columbia.edu/tag/0820)
* [Stacks Project, Tag 081V](https://stacks.math.columbia.edu/tag/081V)
* [Stacks Project, Tag 03ZP](https://stacks.math.columbia.edu/tag/03ZP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The algebra of an integral morphism -/

/-- **The direct-image algebra of an integral morphism of algebraic spaces is integral.**  An
integral morphism is universally closed, by Stacks 0415, and the direct image of the structure
sheaf along a universally closed morphism is integral, by the first assertion of Stacks 0A0Q. -/
theorem isIntegral_pushforwardAlgebra_of_isIntegralHom {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hf : IsIntegralHom B S hS f.hom) :
    (pushforwardAlgebra B S hS (Over.mk f)).IsIntegral :=
  isIntegral_pushforwardAlgebra_of_universallyClosed B S hS f
    ((isIntegralHom_iff_isAffineHom_and_universallyClosed B S hS Y.property X.property
      f.hom).1 hf).2

end AlgebraicGeometry.Space

end
