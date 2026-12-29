/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/ImmersionIntoQuotientStackSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import Mathlib.CategoryTheory.Subfunctor.Image
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Preliminaries.Categories.TwoFibreProductOver
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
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
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Immersions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import Mathlib.CategoryTheory.EssentialImage

/-!
# The invariant subspace cut out by an immersion into a quotient stack

Let `G = (U, R, s, t, c)` be a groupoid in algebraic spaces over an algebraic space `B` over a
scheme `S` of a big fppf site, and let `i : 𝒵 ⟶ [U/R]` be an immersion. Stacks 0505 asserts
that there is an `R`-invariant locally closed subspace `Z ⊆ U` and a presentation
`[Z/R_Z] ⟶ 𝒵` making the triangle over `[U/R]` 2-commutative, and that `Z` is closed —
respectively open — when `i` is a closed — respectively open — immersion.

The subspace the source produces is `U' = 𝒵 ×_{[U/R]} U`, read as a subspace of `U` through the
immersion `U' ⟶ U`. This module proves, as auxiliary steps, the two assertions about that
subspace: that it **is** a locally closed — respectively closed, respectively open — subspace of
`U`, and that it is **`R`-invariant**, for a given immersion `U' ⟶ U` with the right range.

Stacks 0505 itself, with the presentation `[Z/R_Z] ⟶ 𝒵` and the 2-commutative triangle and
under exactly the source's hypotheses, is
`AlgebraicGeometry.Stack.exists_isInvariantLocallyClosed_groupoidPresentation_of_isImmersion` of
`StacksFrontier.AlgebraicGeometry.Stacks.ImmersionQuotientStackPresentation`, which carries the tag;
the immersion `U' ⟶ U` and its range are produced from `i` in
`StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackImmersionBaseChangeSpace`. Nothing in this
module is tagged 0505.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_range_of_mono` and
  `AlgebraicGeometry.Space.prop_range_ι_of_mono`: the range of a monomorphism of presheaves on
  the big fppf site of `S` with algebraic-space source is an algebraic space, and its inclusion
  into the target inherits every relative property of scheme morphisms the monomorphism has.
* `AlgebraicGeometry.Space.isLocallyClosedSubspace_range_of_isImmersion` and
  `AlgebraicGeometry.Space.isOpenSubspace_range_of_isOpenImmersion_of_isAlgebraicSpace`: two
  instances of Stacks 02YU — the step of Stacks 0505 which, from the immersion `U' ⟶ U`,
  produces the locally closed subspace `Z ⊆ U` with `U' ≅ Z`.
* `AlgebraicGeometry.Stack.essImage_quotientStackProjection_iff_exists_twoFibreProductOver`
  and `…_iff_exists_twoFibreProductSquare`: that statement at the cospan of Stacks 0505 — the
  canonical atlas `U ⟶ [U/R]` of Stacks 044R against `i : 𝒵 ⟶ [U/R]` — for the 2-fibre product
  over the site and for the apex of the canonical 2-fibre product square of the 2-category of
  categories fibred in groupoids. **This discharges the essential-image half of the
  hypothesis `hmem` below**: a point of `U` is in the locus `hmem` describes exactly when it is
  carried by an object of `𝒵 ×_{[U/R]} U`.

## The role of the hypotheses below

Stacks 0505's proof has one citation, **Stacks 04Y6**, which produces the 2-fibre product
`U' = 𝒵 ×_{[U/R]} U` together with the presentation of `𝒵` by the restriction of `G` to it. The
2-fibre product itself is available: it is
`CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare` at the canonical atlas
`AlgebraicGeometry.Stack.quotientStackProjectionHom` and at `i`, and the two statements below
identify, with no hypothesis, the locus of `U` its projection covers. The step that reads
that 2-fibre product as an algebraic space over `U` needs `i` to be representable by algebraic
spaces (Stacks 0300); it is done in
`StacksFrontier.AlgebraicGeometry.Stacks.QuotientStackImmersionBaseChangeSpace`, which imports this
module. The statements here therefore take the *space* `U'` as input, in the two pieces the
argument uses:

* an algebraic space `U'` with a morphism `m : U' ⟶ U`, together with the hypothesis that `m`
  is an immersion (respectively a closed, respectively an open immersion) of algebraic spaces.
  In the source this is read off from `i` being one, by Stacks 04XD; in this library that is
  `AlgebraicGeometry.Stack.exists_isImmersion_representingMap_of_isImmersion_quotientStack`;
* the hypothesis that the range of `m` is, pointwise, the locus of `U` the projection of
  `𝒵 ×_{[U/R]} U` covers. In the three statements this is spelled out with essential images,
  as `hmem`; given that `𝒵` is fibred in groupoids it is equivalent to the 2-fibre product
  condition itself, which is what Stacks 04Y6 asserts, and that equivalence is proved rather
  than assumed.

The comparison of a vertical isomorphism with an arbitrary one, which that equivalence needs, is
the new content, and it is
`CategoryTheory.TwoFibreProductOver.essImage_obj_iff_exists_x_eq`, which carries nothing.

Both hypotheses are used; neither is the conclusion. From them the two subspace
assertions of Stacks 0505 are proved: local closedness (respectively closedness,
openness) by the range lemmas below, and `R`-invariance by the 2-morphism of Stacks 044S. No
smoothness of `G` is used anywhere — Stacks 044S holds for any groupoid in algebraic spaces —
so the smoothness hypothesis of Stacks 0505 does not appear.

The remaining assertion of Stacks 0505 — that `[Z/R_Z] ⟶ 𝒵` is a *presentation* and that the
triangle over `[U/R]` is 2-commutative — is proved in
`StacksFrontier.AlgebraicGeometry.Stacks.ImmersionQuotientStackPresentation`.

## Implementation notes

The subspace is `CategoryTheory.Subfunctor.range` of the underlying morphism of presheaves of
`m`, and the isomorphism `U' ≅ Z` of the source's proof is
`CategoryTheory.Subfunctor.toRange`, which is invertible because an immersion of algebraic
spaces is a monomorphism (**Stacks 042R**,
`AlgebraicGeometry.Space.mono_of_isImmersion`). The range lemmas factor through a single
statement for an arbitrary property of scheme morphisms,
`AlgebraicGeometry.Space.prop_range_ι_of_mono`. Its closed instance is **not** given a name
here: it is already
`AlgebraicGeometry.Space.isClosedSubspace_range_of_isClosedImmersion` of
`AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.DescendingFiniteTypeLimitImage`, with the same
statement, so naming it again would duplicate that declaration; the closed case below uses the
general statement inline instead, and that module is not imported.

Invariance is stated for an arbitrary property of the objects of `[U/R]` closed under
isomorphism, and then instantiated at `CategoryTheory.Functor.essImage` of `i`, which carries
that instance in Mathlib. The argument is the one Stacks 0505 runs: the 2-morphism of
Stacks 044S at a point of the arrow space lies over an identity of the site, a morphism of a
category fibred in groupoids lying over an isomorphism is strongly cartesian, and a strongly
cartesian morphism over an isomorphism is an isomorphism.

`CategoryTheory.TwoFibreProductOver.essImage_obj_iff_exists_x_eq` belongs in
`Preliminaries.Categories.TwoFibreProductOver`, which owns that namespace; it is stated here
instead so that this file adds no declaration to a module another file already owns. Its proof
runs the same three steps as
`AlgebraicGeometry.Stack.exists_iso_quotientStackProjection_source_target` above, in the
opposite direction: a lift of the base isomorphism produces an object of `𝒴` over the right
base object, the fill-in property of the target produces the comparison morphism over the
identity, and that morphism is an isomorphism because it lies over one.

The two statements about the cospan of Stacks 0505 are given for the 2-fibre product over the
site and, separately, for the apex of
`CategoryTheory.CatFiberedInGroupoids.twoFibreProductSquare`, the canonical 2-fibre product
square of the 2-category. The second is the square Stacks 04Y6's
`…RepresentablePresentation.atlasBaseChangeSquare` names, but that abbreviation cannot be used:
it is stated for `CategoryTheory.CatFiberedInGroupoids.{u, u, u + 1, u + 1}`, whose morphisms
lie in `Type u`, whereas a quotient stack is a
`CategoryTheory.BasedCategory.{u + 1, u + 1}` — the same universe pin that keeps Stacks 04XD
off a 1-morphism of quotient stacks. The underlying construction is unpinned, so the square is
formed directly, with `AlgebraicGeometry.Stack.quotientStackProjectionHom` as the atlas.

## References

* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 0300](https://stacks.math.columbia.edu/tag/0300)
* [Stacks Project, Tag 042R](https://stacks.math.columbia.edu/tag/042R)
* [Stacks Project, Tag 044F](https://stacks.math.columbia.edu/tag/044F)
* [Stacks Project, Tag 044R](https://stacks.math.columbia.edu/tag/044R)
* [Stacks Project, Tag 044S](https://stacks.math.columbia.edu/tag/044S)
* [Stacks Project, Tag 04XD](https://stacks.math.columbia.edu/tag/04XD)
* [Stacks Project, Tag 04Y6](https://stacks.math.columbia.edu/tag/04Y6)
* [Stacks Project, Tag 0505](https://stacks.math.columbia.edu/tag/0505)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- The range of a monomorphism of presheaves on the big fppf site of `S` whose source is an
algebraic space over `S` is again an algebraic space: the canonical map to the range is
invertible. -/
theorem isAlgebraicSpace_range_of_mono (p : F ⟶ G) [Mono p]
    (hF : IsAlgebraicSpace B S hS F) :
    IsAlgebraicSpace B S hS (Subfunctor.range p).toFunctor :=
  isAlgebraicSpace_of_iso B S hS (asIso (Subfunctor.toRange p)) hF

/-- For a monomorphism `p` of presheaves on the big fppf site of `S`, the inclusion of the range
of `p` has every relative property of scheme morphisms that `p` has: the two differ by
precomposition with the inverse of `CategoryTheory.Subfunctor.toRange`. -/
theorem prop_range_ι_of_mono (Pr : MorphismProperty Scheme.{u}) (p : F ⟶ G) [Mono p]
    (hp : (MorphismProperty.presheaf (MorphismProperty.inverseImage Pr
      (BigFppfOver.toScheme B S hS))) p) :
    (MorphismProperty.presheaf (MorphismProperty.inverseImage Pr
      (BigFppfOver.toScheme B S hS))) (Subfunctor.range p).ι := by
  have heq : (asIso (Subfunctor.toRange p)).inv ≫ p = (Subfunctor.range p).ι :=
    calc (asIso (Subfunctor.toRange p)).inv ≫ p
        = (asIso (Subfunctor.toRange p)).inv ≫
            ((asIso (Subfunctor.toRange p)).hom ≫ (Subfunctor.range p).ι) := by
          rw [asIso_hom, Subfunctor.toRange_ι]
      _ = (Subfunctor.range p).ι :=
          (asIso (Subfunctor.toRange p)).inv_hom_id_assoc (Subfunctor.range p).ι
  exact heq ▸ MorphismProperty.RespectsIso.precomp
    (MorphismProperty.presheaf (MorphismProperty.inverseImage Pr
      (BigFppfOver.toScheme B S hS)))
    (asIso (Subfunctor.toRange p)).inv p hp

/-- **Stacks 02YU, part (2) for the range of an open immersion.** The range of an open immersion
of algebraic spaces over `S` whose source is an algebraic space is an open subspace of the
target.

`AlgebraicGeometry.Space.isOpenSubspace_range_of_isOpenImmersion` is the same statement for a
*representable* source; this is the form Stacks 0505 needs, where the source is an arbitrary
algebraic space. -/
theorem isOpenSubspace_range_of_isOpenImmersion_of_isAlgebraicSpace (p : F ⟶ G)
    (hF : IsAlgebraicSpace B S hS F) (hp : IsOpenImmersion B S hS p) :
    IsOpenSubspace B S hS (Subfunctor.range p) :=
  have : Mono p := mono_of_isImmersion B S hS (isImmersion_of_isOpenImmersion B S hS hp)
  ⟨isAlgebraicSpace_range_of_mono B S hS p hF,
    prop_range_ι_of_mono B S hS _ p hp⟩

end AlgebraicGeometry.Space

end
