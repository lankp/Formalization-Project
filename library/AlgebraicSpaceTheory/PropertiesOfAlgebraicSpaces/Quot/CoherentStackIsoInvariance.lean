/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/CoherentStackIsoInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Basic
public import Mathlib.CategoryTheory.Category.ULift
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStackPullbackStability
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Quot.CoherentStackLimitModules
public import Mathlib.CategoryTheory.Limits.IsConnected
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.LimitPreservingOfFinitePresentation
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Preliminaries.CommutativeAlgebra.Category.Ring.FinitePresentation
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import Preliminaries.Categories.FiberedCategory.OfPresheaf
public import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
public import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
public import Preliminaries.Categories.TwoFibreProductOver
public import Mathlib.CategoryTheory.Adjunction.Basic
public import Mathlib.CategoryTheory.FiberedCategory.HomLift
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
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points

/-!
# `Coh_{X/Y}` depends on `X` over `Y` only up to isomorphism

Let `f : X ⟶ Y` be a finitely presented morphism of algebraic spaces over `S`, the standing data
of Stacks 08KB, and let `e : X' ≅ X` be an isomorphism of algebraic spaces with
`f' = e ≫ f`. Then the stacks of coherent sheaves with proper support `Coh_{X'/Y}` and
`Coh_{X/Y}` are equivalent as categories over the big fppf site of `S`: an object `(T, F)` of
`Coh_{X'/Y}` goes to `(T, (e_T⁻¹)^*F)`, where `e_T : X'_T ≅ X_T` is the induced isomorphism of
base changes. Consequently one of them is an algebraic stack exactly when the other is.

The construction is that of the top row of the square of Stacks 08LP
(`StacksFrontier/AlgebraicGeometry/Quot/CoherentStackBaseChangeUnconditional.lean`), with the
comparison of the two base changes replaced by `e_T`.

## References

* [Stacks Project, Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)
* [Stacks Project, Tag 08LP](https://stacks.math.columbia.edu/tag/08LP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u w

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The base change `X_T` of `f : X ⟶ Y` along a test scheme is a fibre product. -/
theorem isPullback_baseChangeSpace {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (T : SchemesOver Y) :
    IsPullback (baseChangeProjection f T) (baseChangeInclusion f T) f T.hom :=
  AlgebraicSpaces.isPullback_fiberProduct B S hS f ((schemesOverToOver Y).obj T).hom

end AlgebraicGeometry.Space

end
