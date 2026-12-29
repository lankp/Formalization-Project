/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/DescendingFiniteTypeCartesian.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeDifferentialStalk.PullbackMono
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FlatImageSystem
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescSeparated
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatIsomorphismLocusOnBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactSchemeTheoreticDensity
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DenseOpenSchemeLocus

/-!
# Stacks 0CPF: cartesian squares of finite type spaces descend to the stages

Let `B = lim_i B_i` be the limit of a directed inverse system of Noetherian algebraic spaces with
affine transition morphisms, an `AlgebraicGeometry.Space.NoetherianLimitSystem` (Situation 0CP6),
and let `X₁ = X₂ ×_{X₄} X₃` be a cartesian square of algebraic spaces over `B`, quasi-separated
over `B`. Choosing diagrams as in Stacks 0CP8 for the four spaces gives limit descriptions
`X_j = lim_i X^j_i` by their systems of scheme-theoretic images (Stacks 0CP9), and the four
morphisms of the square descend to morphisms of these inverse systems (Stacks 0CPA). Stacks 0CPF
asserts that at every late stage the descended square commutes, that the comparison morphism
`X¹_i ⟶ X²_i ×_{X⁴_i} X³_i` is a closed immersion, and that it is an isomorphism when `a` is flat
and of finite presentation.

## Implementation notes

As in the source, the closed immersion is obtained for the cartesian diagram, whose stages sit
inside `X²_i ×_{X⁴_i} X³_i` by construction, and transported to the given diagram of `X₁` along
the eventual isomorphism of limit descriptions of Stacks 0CPB. That `X₁` is a closed subspace of
`B ×_{B_k} (X²_k ×_{X⁴_k} X³_k)` is seen by exhibiting the inclusion as a composite of two base
changes of the closed immersions `X_j ⟶ B ×_{B_k} X^j_k`, using that `X₄ ⟶ B ×_{B_k} X⁴_k` is a
monomorphism.

For the isomorphism the source uses Stacks 0CPC for all four morphisms and Stacks 0852. Here
Stacks 0CPC is used for `a` alone: once `X₃ = X₄ ×_{X⁴_i} X³_i` with `a_i` flat, `X₁` is the base
change of `X₂ ⟶ X²_i` along the flat morphism `X²_i ×_{X⁴_i} X³_i ⟶ X²_i`, so by Stacks 089E its
scheme-theoretic image is everything, and it is contained in the closed subspace `X¹_i`. Only `a`
therefore needs to be flat and of finite presentation; the source assumes this of `a` and `b`.
Quasi-separatedness is used for `X₁`, `X₃` and `X₄`, and algebraicity of `X₂` for Stacks 089E.

The size hypothesis `small` on the index set is the one of the library's form of Stacks 0CP9.

## References

* [Stacks Project, Tag 0CPF](https://stacks.math.columbia.edu/tag/0CPF)
* [Stacks Project, Tag 0CP6](https://stacks.math.columbia.edu/tag/0CP6)
* [Stacks Project, Tag 0CP8](https://stacks.math.columbia.edu/tag/0CP8)
* [Stacks Project, Tag 0CP9](https://stacks.math.columbia.edu/tag/0CP9)
* [Stacks Project, Tag 0CPA](https://stacks.math.columbia.edu/tag/0CPA)
* [Stacks Project, Tag 0CPB](https://stacks.math.columbia.edu/tag/0CPB)
* [Stacks Project, Tag 0CPC](https://stacks.math.columbia.edu/tag/0CPC)
* [Stacks Project, Tag 089E](https://stacks.math.columbia.edu/tag/089E)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

/-- A morphism whose composite with a monomorphism is a closed immersion is a closed immersion:
it is the base change of the composite along the monomorphism. -/
theorem isClosedImmersion_of_comp_mono (B : BigFppfSite.{u}) (S : Scheme.{u})
    (hS : B.Contains S) {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y) (g : Y ⟶ Z)
    [Mono g] (hfg : IsClosedImmersion B S hS (f ≫ g)) : IsClosedImmersion B S hS f :=
  (isClosedImmersion_isStableUnderBaseChange B S hS).of_isPullback
    (IsPullback.of_horiz_isIso_mono (fst := 𝟙 X) (snd := f) (f := f ≫ g) (g := g)
      ⟨Category.id_comp _⟩) hfg

end AlgebraicGeometry.Space
