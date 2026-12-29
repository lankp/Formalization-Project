/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/RelativeDiagonalMonomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings

/-!
# The relative diagonal of a representable morphism of stacks is a monomorphism (Stacks 04YQ)

Let `S` be a scheme contained in a big fppf site `B` and let `f : 𝒳 ⟶ 𝒴` be a 1-morphism of
algebraic stacks over the big fppf site of `S` which is representable by algebraic spaces. Its
relative diagonal

`Δ_f : 𝒳 ⟶ 𝒳 ×_{f, 𝒴, f} 𝒳`

is representable by algebraic spaces (Stacks 04XS, part (1)), so the relative properties of
Stacks 03YK make sense for it. This file proves two of the five parts of **Stacks 04YQ** for it:
part (3), that `Δ_f` is a monomorphism, and part (4), that `Δ_f` is separated.

The source's proof of part (3) is read off the cartesian square labelled 04XT: for a
scheme-valued point `a = (x, x', α)` of `𝒳 ×_𝒴 𝒳` over `T`, the fibre
`𝒳 ×_{𝒳 ×_𝒴 𝒳, a} T` is `Isom_𝒳(x, x') ×_{Isom_𝒴(f x, f x'), α} T`, and the right vertical
arrow `Isom_𝒳(x, x') ⟶ Isom_𝒴(f x, f x')` is injective as a map of sheaves because `f` is
representable by algebraic spaces — this is the faithfulness clause of **Stacks 02ZY**. So the
left vertical arrow, a base change of it, is a monomorphism. Part (4) is then Stacks 042N: the
diagonal of a monomorphism is an isomorphism, hence a closed immersion.

## Main results

* `AlgebraicGeometry.Space.isSeparated_of_mono`: **Stacks 042N**, a monomorphism of algebraic
  spaces is separated.

## Implementation notes

The §04XB quantifier is written out longhand rather than through
`AlgebraicGeometry.Stack.HasRelativeProperty`, because that abbreviation carries two instance
arguments on the property — stability under base change and locality at the target for the fppf
precoverage — which it does not use, so the longhand form is the same `Prop` with no hypothesis
on the property at all. For a monomorphism the locality instance is not available, and
hypothesising it would weaken the statements for nothing.

The passage from a representing presheaf over `U` to an algebraic space over `S` with a morphism
to the representable space of `U` is `AlgebraicGeometry.spacesOverSmallerBaseFunctor`, the
forward functor of Stacks 04SG, exactly as `AlgebraicGeometry.Stack.HasRelativeProperty` uses it.

The chain from the square 04XT to the conclusion is three steps. The fibre of `Δ_f` over a point
`Y` of `𝒳 ×_𝒴 𝒳` is the category of elements of the presheaf of vertical morphisms over the
comparison isomorphism of `Y` — `CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre`, the
criterion recorded as
`AlgebraicGeometry.Stack.isRepresentableByAlgebraicSpaces_relativeDiagonal_iff`.
That presheaf has at most one section over each object, because two sections have the same image
under `f`. Transporting along the universe-lifted comparison isomorphism makes the representing
presheaf subsingleton-valued, and then the structural morphism of its lower-shriek extension is
injective section by section: a section of the extension over `W` is a factorization
`ψ : W ⟶ U` together with a section of the representing presheaf over `ψ`, and the structural
morphism returns `ψ`.

`CategoryTheory.TwoFibreProductOver.RelativeDiagonalFibre.subsingleton_relVertHom_of_faithful`
and `AlgebraicGeometry.presheaf_of_isIso` are general statements whose natural homes are
`StacksFrontier/CategoryTheory/FiberedInGroupoids/Representability/RelativeDiagonalFibre.lean` and
`library/AlgebraicSpaceTheory/AlgebraicSpaces/Spaces/Category.lean` (beside `presheaf_id_of_iso`, of
which the
second is the generalisation from the identity of a representable presheaf to an arbitrary
isomorphism of presheaves); they are stated here, where they are used.

`AlgebraicGeometry.Space.isSeparated_of_mono` is Stacks 042N, Chapter 67. It is proved here
because Stacks 04YQ part (4) consumes it, and it carries the tag: the statement — a
monomorphism of algebraic spaces is separated — is the whole of 042N, in the generality of an
arbitrary morphism of presheaves on the big fppf site of `S`. The remaining Chapter 67 results
about monomorphisms are in
`library/AlgebraicSpaceTheory/MorphismsOfAlgebraicSpaces/Monomorphisms.lean`, which does not restate
it.

## References

* [Stacks Project, Tag 04YQ](https://stacks.math.columbia.edu/tag/04YQ)
* [Stacks Project, Tag 04XS](https://stacks.math.columbia.edu/tag/04XS)
* [Stacks Project, Tag 04XT](https://stacks.math.columbia.edu/tag/04XT)
* [Stacks Project, Tag 02ZY](https://stacks.math.columbia.edu/tag/02ZY)
* [Stacks Project, Tag 042N](https://stacks.math.columbia.edu/tag/042N)
* [Stacks Project, Tag 03YK](https://stacks.math.columbia.edu/tag/03YK)
* [Stacks Project, Tag 04SG](https://stacks.math.columbia.edu/tag/04SG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A property of morphisms of the big fppf site of `S` which holds for all isomorphisms is
inherited, in the sense of `CategoryTheory.MorphismProperty.presheaf`, by any isomorphism of
presheaves. This generalises `AlgebraicGeometry.presheaf_id_of_iso` from the identity of a
representable presheaf to an arbitrary isomorphism. -/
theorem presheaf_of_isIso (P : MorphismProperty (BigFppfOver B S hS))
    (hP : ∀ ⦃X Y⦄ (f : X ⟶ Y), IsIso f → P f)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ G) (hg : IsIso g) :
    P.presheaf g := by
  have := hg
  refine ⟨Functor.relativelyRepresentable.of_isIso yoneda _, ?_⟩
  intro A C h fst snd hpb
  have : IsIso (yoneda.map snd) := hpb.isIso_snd_of_isIso
  have : IsIso snd := Functor.FullyFaithful.isIso_of_isIso_map Yoneda.fullyFaithful snd
  exact hP snd ‹IsIso snd›

namespace Space

/-- **Stacks 042N.** A monomorphism of algebraic spaces over `S` is separated: its relative
diagonal is an isomorphism, and an isomorphism is a closed immersion.

The statement is made for an arbitrary morphism of presheaves on the big fppf site of `S`; no
algebraic-space hypothesis is used. -/
@[stacks 042N, stacks 0463 "separatedness"]
theorem isSeparated_of_mono {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (g : F ⟶ G) (hg : Mono g) :
    IsSeparated B S hS g := by
  have := hg
  refine presheaf_of_isIso B S hS _ ?_ (pullback.diagonal g) inferInstance
  intro X Y a ha
  have := ha
  change AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map a)
  infer_instance

end Space

end AlgebraicGeometry

end
