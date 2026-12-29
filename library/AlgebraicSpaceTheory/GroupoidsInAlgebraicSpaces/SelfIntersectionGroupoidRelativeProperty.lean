/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/SelfIntersectionGroupoidRelativeProperty.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import SchemeTheory.Descent.LocalOnSourceTopologies.Fppf
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.LocalOnSource.Fppf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.EtaleFppfSourceLocalityTransfer
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsPullback
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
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
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Preliminaries.Categories.FiberedInGroupoids
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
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
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.FiberedCategory.Cartesian
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
public import Mathlib.CategoryTheory.Quotient
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpacesOfComposable
public import Preliminaries.SitesAndSheaves.Descent.IsStack.FiberIso
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced

/-!
# The relative property of a point inherited by its self-intersection groupoid

Let `S` be a scheme contained in a big fppf site `B`, let `𝒳` be a category fibred in groupoids
over the big fppf site of `S`, let `𝒰` be another one representable by an algebraic space `U`, and
let `f : 𝒰 ⟶ 𝒳` be a 1-morphism whose self-intersection `ℛ = 𝒰 ×_{f, 𝒳, f} 𝒰` is representable by
an algebraic space `R`. The target and source morphisms `t`, `s : R ⟶ U` of the self-intersection
groupoid of Stacks 04T4 (4) are the morphisms of algebraic spaces named by the two projections
`pr₀`, `pr₁ : ℛ ⟶ 𝒰`, each of which is a base change of `f` along itself. So every property `P` of
morphisms of algebraic spaces which `f` has in the relative sense of Stacks 03YK is inherited by
`s` and `t`.

This is the step that the proofs of Stacks 04T5 (1) and of the second clause of Stacks 04WY make
to pass from a hypothesis on `f` to a conclusion about the structure morphisms of the groupoid.

## Implementation notes

The two inputs are both general in the property: Stacks 045C
(`AlgebraicGeometry.Stack.hasRelativeProperty_baseChange`) carries the relative property to the
first projection of a 2-fibre product square, and the bridge of Stacks 04XB
(`AlgebraicGeometry.Stack.hasRelativeProperty_iff_prop_representingMap`) reads the relative
property of a 1-morphism between represented categories off the induced morphism of representing
presheaves. The canonical square of the cospan `(f, f)` has apex the self-intersection on the
nose, and its first projection induces exactly
`AlgebraicGeometry.Stack.SelfIntersection.relationTarget`, so the two compose with no comparison
to insert.

Both inputs speak of the *first* projection of a 2-commutative square, while the source morphism
is named by the second. The second projection is made into a first one by
`CategoryTheory.Bicategory.isTwoFibreProduct_swap`: exchanging the two legs of a 2-commutative
square and inverting its filler sends 2-fibre products to 2-fibre products, so the swapped
canonical square is again one and its first projection is `pr₁`.

Both halves of the clause of Stacks 04WY are instances of
`AlgebraicGeometry.Stack.SelfIntersection.prop_relationSource` and `...prop_relationTarget`, whose
property must be local at the target for the fppf precoverage — the form in which the relative
properties of Stacks 03YK ask for it. Flatness is so by Stacks 041W and the comparison of
precoverages, and that instance is recorded here because flatness, unlike smoothness
(Stacks 0429), does not yet carry it. Local finite presentation is so by
`AlgebraicGeometry.Space.isLocallyOfFinitePresentation_isLocalAtTarget_fppf`, which is proved at
the fppf level rather than inherited from an fpqc form: the argument that gives target locality
for flatness composes the property with a member of the covering family, and local finite
presentation after flat is not locally of finite presentation, whereas a member of an *fppf*
covering is itself locally of finite presentation.

Base-change stability of local finite presentation (Stacks 03XR) is available as a theorem rather
than an instance, and is promoted here beside the flat one: a relative property appears in the
*statement* of the lfp clause, so the instance must be in scope before the proof begins and
cannot be supplied inside it.

## References

* [Stacks Project, Tag 03XR](https://stacks.math.columbia.edu/tag/03XR)
* [Stacks Project, Tag 041W](https://stacks.math.columbia.edu/tag/041W)
* [Stacks Project, Tag 03YK](https://stacks.math.columbia.edu/tag/03YK)
* [Stacks Project, Tag 045C](https://stacks.math.columbia.edu/tag/045C)
* [Stacks Project, Tag 04T4](https://stacks.math.columbia.edu/tag/04T4)
* [Stacks Project, Tag 04T5](https://stacks.math.columbia.edu/tag/04T5)
* [Stacks Project, Tag 04XB](https://stacks.math.columbia.edu/tag/04XB)
* [Stacks Project, Tag 04WY](https://stacks.math.columbia.edu/tag/04WY)
-/

@[expose] public section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u v

/- Stacks 03MO, stability of flatness under base change, and Stacks 03XR, the same for local
finite presentation, are proved in the tree as theorems rather than instances; the relative
properties of Stacks 03YK ask for them as instances already when their statements are
elaborated. The same holds of locality at the target for the fppf precoverage, Stacks 041W. -/
attribute [instance] isFlat_isStableUnderBaseChange isLocallyOfFinitePresentation_isStableUnderBaseChange

end AlgebraicGeometry.Space

end
