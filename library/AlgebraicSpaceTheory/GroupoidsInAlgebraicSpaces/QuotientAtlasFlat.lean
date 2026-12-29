/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/QuotientAtlasFlat.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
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
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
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
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Preliminaries.Stacks.FiberedCategory.Inertia

/-!
# The atlas of a quotient stack is flat, locally of finite presentation and surjective

Let `G = (U, R, s, t, c)` be a groupoid in algebraic spaces over an algebraic space `B` over a
scheme `S` of a big fppf site, and let `π : S_U ⟶ [U/R]` be the canonical projection of
Stacks 044R. **Stacks 06FH** says that if `s` and `t` are flat and locally of finite presentation
then `π` is flat, locally of finite presentation and surjective, in the relative sense of
Stacks 03YK.

## Implementation notes

The reduction of the three conclusions to a property of one morphism of algebraic spaces is
`AlgebraicGeometry.Stack.hasRelativeProperty_quotientStackProjectionHom_of_representingMap`: the
local essential surjectivity of `π` that Stacks 045D asks for holds with no hypothesis on the
groupoid, descent along `π` reduces each conclusion to the first leg of a 2-fibre product of `π`
with itself, and the Stacks 04XB bridge reads a relative property of a 1-morphism of represented
categories off the induced morphism of representing presheaves. What that reduction does not
supply is the identification of the 2-fibre product, which is Stacks 04M9; `Presentation` carries
it as data.

**Where Stacks 04M9 comes from.** The library's Stacks 04M9,
`AlgebraicGeometry.Stack.quotientStack_twoFibreProduct`, is terminality in the 2-category of
*stacks* in groupoids over the big fppf site, whereas the descent result above consumes
terminality in the 2-category of *categories* fibred in groupoids, and the first does not formally
give the second. `AlgebraicGeometry.Stack.QuotientAtlas.presentation`, in
`StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/Quotient/QuotientAtlasPresentation.lean`, builds
a `Presentation` from that Stacks 04M9 and the representability of `π` alone. The statements
below take a `Presentation` as an argument, so
that what they assert is that **Stacks 04M9 together with the hypotheses of Stacks 06FH on `s` is
sufficient**, every other input being discharged.

**Representability of `π`** is likewise a field of `Presentation`. Stacks 06FH takes it from
Algebraic Stacks, Lemma 94.17.1; the library proves it with nothing carried as
`AlgebraicGeometry.Stack.representable_quotientStackProjectionHom`. The statement of Stacks 06FH
under exactly its hypotheses, with representability of `π` part of the conclusion, is
`AlgebraicGeometry.Stack.exists_hasRelativeProperty_flat_lfp_surjective_quotientStackProjectionHom`
in `StacksFrontier/AlgebraicGeometry/Stacks/QuotientStackDiagonalUnconditional.lean`.

**Only the source map is constrained.** Groupoid inversion identifies `s` and `t`, so the
hypotheses of Stacks 06FH on `t` are not used; and the surjectivity conclusion needs no hypothesis
at all, because the identity arrow at a point of the object space is a preimage of it under `s` —
which is `AlgebraicGeometry.Stack.QuotientAtlas.isSurjective_source`, the formal counterpart of
the source's remark that `s` has the groupoid identity as a section.

The three morphism properties are spelled exactly as the locality and base-change results state
them, which is what instance search needs; the two instances of flatness are recorded here
because the corresponding results are theorems rather than instances in the tree, while a
relative property needs them in scope already when its statement is elaborated. Base-change
stability of local finite presentation is already an instance where it is proved, in
`library/AlgebraicSpaceTheory/TopologiesOnAlgebraicSpaces/Spaces/CoveringComparison.lean`.

## References

* [Stacks Project, Tag 03ME](https://stacks.math.columbia.edu/tag/03ME)
* [Stacks Project, Tag 03MO](https://stacks.math.columbia.edu/tag/03MO)
* [Stacks Project, Tag 03XR](https://stacks.math.columbia.edu/tag/03XR)
* [Stacks Project, Tag 03YK](https://stacks.math.columbia.edu/tag/03YK)
* [Stacks Project, Tag 041Q](https://stacks.math.columbia.edu/tag/041Q)
* [Stacks Project, Tag 041T](https://stacks.math.columbia.edu/tag/041T)
* [Stacks Project, Tag 041W](https://stacks.math.columbia.edu/tag/041W)
* [Stacks Project, Tag 043W](https://stacks.math.columbia.edu/tag/043W)
* [Stacks Project, Tag 044R](https://stacks.math.columbia.edu/tag/044R)
* [Stacks Project, Tag 045D](https://stacks.math.columbia.edu/tag/045D)
* [Stacks Project, Tag 04M9](https://stacks.math.columbia.edu/tag/04M9)
* [Stacks Project, Tag 04XB](https://stacks.math.columbia.edu/tag/04XB)
* [Stacks Project, Tag 06FH](https://stacks.math.columbia.edu/tag/06FH)
-/

@[expose] public section

open CategoryTheory Opposite

namespace AlgebraicGeometry.Stack.QuotientAtlas

universe u t

section Properties

variable (C : BigFppfSite.{u}) (S : Scheme.{u}) (hS : C.Contains S)

/- **Stacks 03MO** as an instance: flatness of morphisms of algebraic spaces over `S` is stable
under base change. It is a theorem in the tree, and the relative properties of Stacks 03YK ask
for it as an instance already when their statements are elaborated. -/
attribute [instance] Space.isFlat_isStableUnderBaseChange

end Properties

end AlgebraicGeometry.Stack.QuotientAtlas

end
