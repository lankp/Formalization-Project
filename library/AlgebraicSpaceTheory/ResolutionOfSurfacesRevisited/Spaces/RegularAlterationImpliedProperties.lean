/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RegularAlterationImpliedProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.PureModules.Purity
public import SchemeTheory.MorphismsOfSchemes.Normalization.Japanese
public import SchemeTheory.Schemes.QuasiCoherent.PushforwardAffine
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Properties.Regular
public import Mathlib.CategoryTheory.Subfunctor.Image
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Finite
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralGenericallyFinite
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RationalMaps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.FundamentalGroupsOfSchemes.Descent.EtaleLocal.Normal
public import SchemeTheory.Descent.LocalOnSource.Fpqc
public import SchemeTheory.Descent.LocalProperties.Criterion
public import SchemeTheory.Descent.FiniteLocallyFree.FpqcDescent
public import SchemeTheory.MoreOnMorphisms.NormalMorphism
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Preliminaries.Fields.Flat.FaithfullyFlat.Basic
public import SchemeTheory.Varieties.Geometrically.BaseChange
public import SchemeTheory.Varieties.Geometrically.NormalTFAE
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.FaithfullyFlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.FieldTheory.PurelyInseparable.PerfectClosure
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import SchemeTheory.Varieties.Morphisms.CohenMacaulay.FieldExtensionStalk
public import SchemeTheory.Varieties.Geometrically.Normal
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import SchemeTheory.MoreOnMorphisms.FppfLocalTarget
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
public import SchemeTheory.Descent.Morphisms.SyntomicScheme
public import SchemeTheory.TopologiesOnSchemes.Fppf.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fpqc.Coverings
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointTopologyEtaleOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedBasicOpenNonempty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import SchemeTheory.MorphismsOfSchemes.Descent.EtaleLocal.FiniteTypeLocalAtSource
public import SchemeTheory.MoreOnFlatness.Morphisms.FlatMorphisms.EtaleBase
public import SchemeTheory.MorphismsOfSchemes.FlatMorphisms.GenericFlatness
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClopenPartRepresentable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresSchemes
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Unramified
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatFiniteTypeModuleLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCover
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsOfPullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SubspaceImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSiteObject
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.SpecialCoverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactEtaleLocalTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RationalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Normal
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.EtaleLocalHom
public import SchemeTheory.MorphismsOfSchemes.Etale.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Smooth.IntegralClosure
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Defs
public import Preliminaries.CommutativeAlgebra.Flat.ReducedFibres
public import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
public import Preliminaries.CommutativeAlgebra.Nagata.FiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import Preliminaries.Topology.Noetherian.QuasiCompactLocally
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CodimensionZeroPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteEtaleLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.EtaleAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralFiniteTfae
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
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
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack
public import Preliminaries.Categories.TwoFibreProduct.OverDiagonalBaseChange
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Implied properties of an algebraic space carrying a regular alteration

An integral algebraic space over `S` which admits an alteration whose source is regular has a
dense open subspace which is regular, and its normalization is finite over it. These are the two
assertions of Stacks 0BHT, and the algebraic-space forms of
`AlgebraicGeometry.exists_dense_open_isRegular` and
`AlgebraicGeometry.normalization_isFinite_of_regular_alteration`, the two assertions of
Stacks 0BGG for schemes.

## Main results

* `AlgebraicGeometry.Space.exists_isDenseOpenSubspace_hasEtaleLocalProperty_isRegular` is the
  dense regular open subspace, the assertion of Stacks 0BHT that `Y` has a regular dense open.
* `AlgebraicGeometry.Space.NormalizationData.isFinite_hom_of_regular_alteration` is the source's
  argument for finiteness of the normalization, for a target represented by an affine object of
  the site and given that the global functions of `X` are finite over it.

Stacks 0BHT itself, with both assertions, is
`AlgebraicGeometry.Space.isFinite_normalization_and_exists_isDenseOpenSubspace_isRegular` in
`StacksFrontier.AlgebraicGeometry.Spaces.NoetherianRegularAlteration`, whose finiteness assertion,
`AlgebraicGeometry.Space.isFinite_normalization_of_regular_alteration`, is proved by a different
argument, through Chow's lemma over an affine chart.

## Implementation notes

Regularity of an algebraic space is the étale-local scheme property
`AlgebraicGeometry.IsRegular` of Stacks 03E6, written out as
`AlgebraicGeometry.Space.HasEtaleLocalProperty`, as it is in Stacks 0BGT
(`AlgebraicGeometry.Space.isNormal_of_isRegular`); an open subspace is a subfunctor which is an
open subspace in the sense of Stacks 02YU, and density of it is density of the range of the map
it induces on points, which is `AlgebraicGeometry.Space.IsDenseOpenSubspace`.

**Two hypotheses of the source are unused.** The source assumes `Y` Noetherian; only
reducedness of `Y` is used here, and that is part of integrality. The source also uses the
nonempty open subspace over which an alteration is finite, in order to shrink it until the
morphism becomes flat; generic flatness is applied here to `f` itself, so that open subspace
plays no part and neither does the finiteness over it. Both omissions strengthen the statement.

The argument of the source is generic flatness followed by descent of regularity. Stacks 06QS,
`AlgebraicGeometry.Space.exists_dense_open_genericFlatness`, applied to `f` and to the structure
sheaf of `X` produces a dense open subspace `V ⊆ Y` over which `f` becomes flat and locally of
finite presentation; properness supplies the finite-type hypothesis it asks of `f`, and
reducedness of `Y` is the hypothesis it asks of the target. The base change `X ×_Y V ⟶ V` is
then surjective, because `f` is — a universally closed morphism is closed, and a closed
dominant morphism is surjective — and `X ×_Y V` is regular, being étale over `X` through the
base change of the open immersion `V ⟶ Y`. Stacks 06MK, the locally-of-finite-presentation form
of `AlgebraicGeometry.Space.hasEtaleLocalProperty_isRegular_of_isSurjective_of_isFlat`,
descends regularity from `X ×_Y V` to `V`. That descent is where the source cites Stacks 07NG,
regularity descending along a faithfully flat ring map: the engine of Stacks 06MK is
`IsRegularLocalRing.of_flat_of_isLocalHom` on the local rings of a square of étale charts, which
is the same content for the local rings the source's faithfully flat morphism induces.

The two conditions `AlgebraicGeometry.Space.IsQuasicoherentOnCharts` and
`AlgebraicGeometry.Space.IsFiniteTypeOnCharts` that Stacks 06QS asks of the module are proved
here for the structure sheaf, by transporting the corresponding scheme-level facts along
`AlgebraicGeometry.Space.restrictToChartSchemeUnitIso`: the restriction of the structure sheaf
of an algebraic space to an étale scheme chart is the structure sheaf of that chart.

### Finiteness of the normalization: why the target is representable and affine

**The source's Step 1 is not available.** It reduces finiteness of the normalization to the case
`Y = Spec A` with `A` a Noetherian *domain* by étale localization. That reduction is invalid for
algebraic spaces: an étale scheme chart of an integral algebraic space is reduced and decent but
need not be irreducible, the number of branches at a point being an étale-local invariant. The
step of the source that fails is the appeal to Stacks 0BH3,
`AlgebraicGeometry.Space.isNormalDomain_globalSections_of_isIntegralSpace`, which requires an
*integral* algebraic space: the base change of `X` to a reducible chart is regular, hence normal,
but not irreducible. Assuming instead that the chart is integral does not repair this, because
the base change of `X` along it is étale over `X` and so need not be irreducible either.

What is formalized is therefore the case the source reduces to, namely a target represented by an
affine object `Z` of the site whose scheme is integral and locally Noetherian — that is
`Y = Spec A` for a Noetherian domain `A` — in which the algebraic space Stacks 0BH3 is applied to
is `X` itself, which `AlgebraicGeometry.Space.IsAlteration` already makes integral. Confining a
clause of a tag to a representable algebraic space is the established shape in this chapter: see
`AlgebraicGeometry.Space.NormalizationData.isFinite_of_representable_of_isAnalyticallyUnramified`
for Stacks 0BHR. The general finiteness statement is proved by another route, which avoids both
the reduction and the input below, in
`AlgebraicGeometry.Space.isFinite_normalization_of_regular_alteration`.

**One input is a hypothesis**, `h02O6`: the degree-zero case of Stacks 02O6, equivalently
Stacks 08AR at `i = 0`, asserting that the ring of global regular functions on an algebraic
space proper over `Spec A` is a finite `A`-module. Stacks 08AR is
`AlgebraicGeometry.Space.isCoherent_higherDirectImage_of_isProper`; the passage from it to the
spelling of the hypothesis here is not made in this library. Its scheme
form is: `AlgebraicGeometry.FiniteGlobalSectionsOfProper` is proved by
`AlgebraicGeometry.finiteGlobalSectionsOfProper`, which is what makes the scheme analogue
`AlgebraicGeometry.normalization_isFinite_of_regular_alteration` unconditional — but that form
quantifies over schemes over `Spec A` and so does not apply to an algebraic space. The hypothesis
is phrased as
the existence of an injective finite ring map from `A` into the ring of global functions that
Stacks 0BH3 speaks about, which is the spelling the two compose at; injectivity is part of it
because this library has no global-sections functoriality for algebraic spaces at that spelling,
so the canonical pullback map — which the source makes injective by dominance of `f` — cannot be
named here. Phrasing the input existentially makes it weaker, hence the statement stronger, than
pinning that map would.

With `h02O6` in hand the source's Step 2 runs as written. `A = Γ(Z, ⊤)` is a Noetherian domain;
`X` is regular, hence normal by Stacks 0BGT (`AlgebraicGeometry.Space.isNormal_of_isRegular`),
hence its ring `C` of global regular functions is a normal domain by Stacks 0BH3; the integral
closure of `A` in its fraction field embeds into `C`, because `C` is integrally closed in its own
fraction field, and is therefore a finite `A`-module since `A` is Noetherian. Over the affine
`Z` the normalization morphism is the spectrum of that integral closure, by Stacks 035P
(`AlgebraicGeometry.preimageNormalizationIsoSpecIntegralClosure`), and the chart condition of the
normalization data identifies it with the normalization morphism of the space.

## References

* [Stacks Project, Tag 0BHT](https://stacks.math.columbia.edu/tag/0BHT)
* [Stacks Project, Tag 0BGG](https://stacks.math.columbia.edu/tag/0BGG)
* [Stacks Project, Tag 06QS](https://stacks.math.columbia.edu/tag/06QS)
* [Stacks Project, Tag 06MK](https://stacks.math.columbia.edu/tag/06MK)
* [Stacks Project, Tag 07NG](https://stacks.math.columbia.edu/tag/07NG)
* [Stacks Project, Tag 0ADA](https://stacks.math.columbia.edu/tag/0ADA)
* [Stacks Project, Tag 0BGT](https://stacks.math.columbia.edu/tag/0BGT)
* [Stacks Project, Tag 0BH3](https://stacks.math.columbia.edu/tag/0BH3)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
* [Stacks Project, Tag 035P](https://stacks.math.columbia.edu/tag/035P)
* [Stacks Project, Tag 07U4](https://stacks.math.columbia.edu/tag/07U4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u v

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

set_option synthInstance.maxHeartbeats 400000 in
-- `HasPullbacks` for presheaves on the big fppf site needs a deep instance search
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out without
this shortcut). -/
local instance hasPullbacks_presheaf_RegularAlterationImpliedProperties :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high) hasPullback_presheaf_RegularAlterationImpliedProperties
    {P Q R : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : P ⟶ R) (g : Q ⟶ R) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-! ### The structure sheaf as a module which is quasi-coherent of finite type on charts -/

/-- The structure sheaf of an algebraic space over `S`, as a module over itself. -/
noncomputable abbrev unitModule (hX : IsAlgebraicSpace B S hS X) :
    Modules.{u, u} B S hS X hX :=
  SheafOfModules.unit
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X hX).O))

/-! ### Stacks 0BHT: finiteness of the normalization over a representable affine target -/

/-- Finiteness of a morphism of schemes, packaged as a morphism property, satisfies the affine
criterion of finiteness of the ring map on sections. This is the local instance of
`library/SchemeTheory/MorphismsOfSchemes/Normalization/Japanese.lean`, restated because it is not
exported. -/
local instance hasAffineProperty_finiteProp' :
    HasAffineProperty finiteProp.{u} (affineAnd RingHom.Finite) := by
  rw [HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
    RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan]
  intro X Y f
  simp [finiteProp, _root_.AlgebraicGeometry.isFinite_iff]

end AlgebraicGeometry.Space

end
