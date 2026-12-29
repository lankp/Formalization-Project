/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/PresheafRepresentability.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
public import Preliminaries.Categories.Pullback
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.Fibered
public import Preliminaries.Categories.FibredOneMorphism
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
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
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibreRestrict

/-!
# Representability of a map of presheaves and of its fibred category (Stacks 0458)

Let `S` be a scheme contained in a big fppf site `B` and let `a : F ⟶ G` be a map of set-valued
presheaves on the big fppf site of `S`. Then `a` is representable by algebraic spaces in the sense
of Stacks 02YQ — every base change of `a` along a scheme-valued point of `G` is an algebraic space
over `S` — exactly when the 1-morphism of categories fibred in groupoids it induces is
representable by algebraic spaces in the sense of Stacks 02ZW. A property of morphisms of
algebraic spaces over `S` which is stable under base change and local on the target then holds of
`a` in the sense of Stacks 03XZ exactly when it holds of that 1-morphism in the relative sense of
Stacks 03YK.

Both sides test the same object. A scheme-valued point of the category of elements of `G` over a
scheme `U` over `S` names a section of `G` over `U` and conversely, and the base change of the
1-morphism along such a point is represented by the fibre of `a` over that section, a presheaf on
the big fppf site of `U`. The relocalization of that fibre along the structure morphism of `U` is
the base change of `a` along the section, so the two conditions differ only by passing between an
algebraic space over `U` and its lower-shriek extension to `S`, which is Stacks 03I5 (2) in one
direction and a fibre product of algebraic spaces over `U` in the other.

## Main results

* `AlgebraicGeometry.Space.isAlgebraicSpace_fibreOfSection`: the fibre of a map of presheaves over
  a scheme-valued point of its target is an algebraic space over that scheme as soon as the base
  change of the map along that point is an algebraic space over `S`.

## Implementation notes

The representing presheaf of a base change is
`CategoryTheory.PresheafOfCategories.twoFibreProductPresheaf`, and
`CategoryTheory.PresheafOfCategories.fibreOfSection_eq_twoFibreProductPresheaf` identifies it with
`CategoryTheory.OverShriek.fibreOfSection`; everything else is read off the two cartesian squares
that fibre carries. One slice up,
`CategoryTheory.PresheafOfCategories.exists_isPullback_relocalize_twoFibreProductPresheaf` says
its relocalization is the base change of `a` along the section, which gives the implication from
the 1-morphism to the map of presheaves by Stacks 03I5 (2). On the slice of `U`,
`CategoryTheory.OverShriek.isPullback_fibreOfSectionι` says the fibre is the fibre product of the
restriction of `a` and of the point named by the section; pasting that with the restriction of the
cartesian square of the base change exhibits it as a fibre product of restrictions of algebraic
spaces, where Stacks 02X2 and Stacks 03I5 (1) apply. That pasting is the content of
`AlgebraicGeometry.Space.isAlgebraicSpace_fibreOfSection`, and it is where the implication from
the map of presheaves to the 1-morphism is paid for.

The representing presheaf a consumer of Stacks 02ZW supplies is arbitrary, so in that direction it
is first identified with the canonical one by
`CategoryTheory.PresheafOfCategories.isoOfEquivalenceOver`.

The induced 1-morphism is `AlgebraicGeometry.Stack.associatedMap`, which is packaged as a subtype
recording its value in each fibre; the representability statement is about its underlying based
functor, so the statement reads the first component. The category of elements of a presheaf of
discrete groupoids and the category of elements of the same presheaf viewed as a presheaf of
discrete categories agree by construction, which is what lets the apparatus of
`CategoryTheory.PresheafOfCategories` apply to `AlgebraicGeometry.Stack.fibredCategory`.

Stacks 045A is stated here rather than alongside the comparison it rests on, because the relative
property of Stacks 03YK carries a representability witness for the 1-morphism in its signature
and the only hypothesis the statement has is representability of `a`: the witness is the image of
that hypothesis under the equivalence proved above. Both directions rest on the single comparison
`AlgebraicGeometry.Stack.prop_pullback_iff_prop_representative`, which is stated for a point of
the category of elements of `G` *and* a section of `G` naming the same family of elements. The
forward direction feeds it the section `CategoryTheory.PresheafOfCategories.sectionOfPoint` that
the point names, the backward direction the point
`AlgebraicGeometry.Stack.pointOfSchemePoint` that the section names.

## References

* [Stacks Project, Tag 0458](https://stacks.math.columbia.edu/tag/0458)
* [Stacks Project, Tag 02YQ](https://stacks.math.columbia.edu/tag/02YQ)
* [Stacks Project, Tag 02ZW](https://stacks.math.columbia.edu/tag/02ZW)
* [Stacks Project, Tag 03I5](https://stacks.math.columbia.edu/tag/03I5)
* [Stacks Project, Tag 03XZ](https://stacks.math.columbia.edu/tag/03XZ)
* [Stacks Project, Tag 03YK](https://stacks.math.columbia.edu/tag/03YK)
* [Stacks Project, Tag 045A](https://stacks.math.columbia.edu/tag/045A)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.OverShriek Opposite
open CategoryTheory.PresheafOfCategories

namespace AlgebraicGeometry

universe u

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

namespace Space

/-- **The fibre of a map of presheaves over a scheme-valued point of its target is an algebraic
space over that scheme**, as soon as the base change of the map along that point is an algebraic
space over `S`.

The fibre is the fibre product, on the big fppf site of `U`, of the restriction of `a` along the
structure morphism of `U` and of the point of the restriction of `G` named by `β`
(`CategoryTheory.OverShriek.isPullback_fibreOfSectionι`). Restricting the cartesian square of the
base change identifies that fibre product with one whose three other corners are restrictions of
algebraic spaces over `S`, namely of the base change, of the representable presheaf of `U` and of
the representable presheaf of the identity of `U`; Stacks 03I5 (1) and Stacks 02X2 then apply. -/
theorem isAlgebraicSpace_fibreOfSection (U : BigFppfOver B S hS)
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (a : F ⟶ G)
    (β : yoneda.obj (Over.mk U.hom) ⟶ G)
    (hβ : IsAlgebraicSpace B S hS (pullback β a)) :
    IsAlgebraicSpace B U.left.1 U.left.2 (fibreOfSection U.hom a β) := by
  have hrestrict := (IsPullback.of_hasPullback β a).map (relocalizeRestrict U.hom)
  have hpaste := (IsPullback.of_hasPullback
    ((relocalizeRestrict U.hom).map (pullback.fst β a))
    (pointOfSection U.hom (𝟙 (yoneda.obj (Over.mk U.hom))))).paste_horiz hrestrict.flip
  rw [← pointOfSection_eq U.hom β] at hpaste
  refine isAlgebraicSpace_of_iso B U.left.1 U.left.2
    (hpaste.isoIsPullback _ _ (isPullback_fibreOfSectionι U.hom a β)) ?_
  exact isAlgebraicSpace_pullback B U.left.1 U.left.2 _ _
    (isAlgebraicSpace_relocalizeRestrict B U.left.1 S U.left.2 hS U.hom _ hβ)
    (isAlgebraicSpace_yoneda B U.left.1 U.left.2 (Over.mk (𝟙 U.left)))
    (isAlgebraicSpace_relocalizeRestrict B U.left.1 S U.left.2 hS U.hom _
      (isAlgebraicSpace_yoneda B S hS (Over.mk U.hom)))

end Space

end AlgebraicGeometry

end
