/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FlatImageSystem.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.SmallDominantIndex
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IdentityMorphismProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ChartNoetherianSituation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ImageSystemProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeLimitApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingMorphismProperties
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FinitePresentationDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatIsomorphismLocusOnBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactSchemeTheoreticDensity

/-!
# Stacks 0CPC: flat morphisms of finite presentation between image systems

Let `B = lim_i B_i` be the limit of a directed inverse system of Noetherian algebraic spaces
over a scheme `S` with affine transition morphisms (Situation 0CP6,
`AlgebraicGeometry.Space.NoetherianLimitSystem`), let `f : X ⟶ Y` be a morphism of algebraic
spaces quasi-separated over `B`, let `X = lim X_i` and `Y = lim Y_i` be the limit descriptions
by scheme-theoretic images attached to two diagrams as in Stacks 0CP8 (Stacks 0CP9), and let
`(f_i)_{i ≥ i₀}` be a morphism of these inverse systems with limit `f` (Stacks 0CPA). Stacks
0CPC asserts that if `f` is flat and of finite presentation, then for all sufficiently large
`i₃` the morphism `f_{i₃}` is flat, `X = Y ×_{Y_{i₃}} X_{i₃}`, and `X_i = Y_i ×_{Y_{i₃}} X_{i₃}`
for every `i ≥ i₃`.

The proof is that of the source. By Stacks 07SK the morphism `f` is the base change of a
morphism `u : U ⟶ Y_n` of finite presentation along `Y ⟶ Y_n`, and by Stacks 08K0 the stage
`n` can be chosen so that `u` is flat. The base changes `U_l = Y_l ×_{Y_n} U` then form a second
inverse system with limit `X`, and the image system of `X` is eventually isomorphic to it over
the system `(Y_l)`: the morphism `X ⟶ U` is defined over a stage `X_p`, giving `X_l ⟶ U_l`,
and the morphism `X ⟶ X_p` is defined over a stage `U_l`, giving `U_l ⟶ B_l ×_{B_{i₁}} W`,
which factors through the scheme-theoretic image `X_l` because `X ⟶ U_l` is
scheme-theoretically dense: it is the base change of `Y ⟶ Y_l`, whose image is all of `Y_l`,
along the flat morphism `U_l ⟶ Y_l` (Stacks 089E). The two composites are identities at all
sufficiently late stages by the injectivity half of Stacks 0CP4. For the system `(U_l)` the three
assertions hold on the nose.

Where the source replaces the diagram for `X` by the one coming from `X ⟶ U ⟶ B_n` and then
compares the two image systems (Remark 0CPB), the comparison here is made directly between the
image system of the given diagram and the system of base changes `U_l`.

## Implementation notes

The index type is small for the site, `#I < B.cutoff.ord.cof`, as in the library's forms of
Stacks 0CP9 and 0CPA: it is the condition under which the limits of the affine charts of the
system lie in the big fppf site, so that `X` is the limit of its image system.

The conclusion is stated for every stage `k ≥ i₃` rather than for one stage `i₃ > i₀`; this is
the source's assertion for each such `k`, and it is what makes the statement non-vacuous when
`i₀` is a largest index.

## References

* [Stacks Project, Tag 0CPC](https://stacks.math.columbia.edu/tag/0CPC)
* [Stacks Project, Tag 0CP6](https://stacks.math.columbia.edu/tag/0CP6)
* [Stacks Project, Tag 0CP9](https://stacks.math.columbia.edu/tag/0CP9)
* [Stacks Project, Tag 0CPA](https://stacks.math.columbia.edu/tag/0CPA)
* [Stacks Project, Tag 0CPB](https://stacks.math.columbia.edu/tag/0CPB)
* [Stacks Project, Tag 07SK](https://stacks.math.columbia.edu/tag/07SK)
* [Stacks Project, Tag 08K0](https://stacks.math.columbia.edu/tag/08K0)
* [Stacks Project, Tag 089E](https://stacks.math.columbia.edu/tag/089E)
* [Stacks Project, Tag 0CP4](https://stacks.math.columbia.edu/tag/0CP4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
private instance (priority := high) hasLimit_cospan_presheaf_FlatImageSystem
    {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

attribute [local simp] pullback.lift_fst pullback.lift_snd pullback.lift_fst_assoc
  pullback.lift_snd_assoc

/-! ### Flatness and finite presentation of isomorphisms -/

/-- An isomorphism of algebraic spaces over `S` is flat: it is a base change of an identity. -/
theorem isFlat_of_isIso {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (e : F ⟶ G) [IsIso e]
    (algG : IsAlgebraicSpace B S hS G) : IsFlat B S hS e :=
  isFlat_of_isPullback_of_isAlgebraicSpace B S hS
    (IsPullback.of_horiz_isIso (fst := e) (snd := e) (f := 𝟙 G) (g := 𝟙 G) ⟨by simp⟩)
    algG algG (isFlat_id B S hS algG)

end AlgebraicGeometry.Space

end
