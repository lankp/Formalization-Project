/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupSpaces/TorsorsWithEquivariantMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.Zariski
public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import Mathlib.CategoryTheory.Monoidal.Internal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.SeparatedQuasiFiniteEtaleDescent
import AlgebraicSpaceTheory.AlgebraicSpaces.Size.BigFppfSite
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductDecomposition
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductPullback
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
import AlgebraicSpaceTheory.AlgebraicSpaces.Stacks.PresheafRepresentability
import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
import AlgebraicSpaceTheory.Bootstrap.Spaces.Quotients.CoveringMap
import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Sheaf
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.RelationsOverSpace
import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeMorphism
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.CategoryTheory.Groupoid.Discrete
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.Representable
import Mathlib.CategoryTheory.Quotient
import Mathlib.CategoryTheory.ShrinkYoneda
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import Mathlib.CategoryTheory.Sites.LocallyInjective
import Mathlib.CategoryTheory.Sites.LocallySurjective
import Mathlib.CategoryTheory.Sites.Over
import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Mathlib.CategoryTheory.Subobject.Basic
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Radical.NatInt
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.NormNum.Irrational
import Mathlib.Tactic.NormNum.IsCoprime
import Mathlib.Tactic.NormNum.IsSquare
import Mathlib.Tactic.NormNum.LegendreSymbol
import Mathlib.Tactic.NormNum.ModEq
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.NatLog
import Mathlib.Tactic.NormNum.NatSqrt
import Mathlib.Tactic.NormNum.Ordinal
import Mathlib.Tactic.NormNum.Parity
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.NormNum.RealSqrt
import Mathlib.Topology.Sheaves.Init
import Preliminaries.Categories.FiberedCategory.CategoryOfElements
import Preliminaries.Categories.FiberedCategory.IdentityFunctor
import Preliminaries.Categories.FiberedCategory.OfPresheaf
import Preliminaries.Categories.FiberedInGroupoids
import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
import Preliminaries.Categories.FiberedInGroupoids.Split
import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
import Preliminaries.Categories.Pullback
import Preliminaries.Categories.TwoFibreProductOver
import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
import Preliminaries.ModulesOnSites.Presheaf.WellPowered
import Preliminaries.ModulesOnSites.Sheaf.EpiImageSubsheaf
import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
import Preliminaries.SetTheory.Coverings
import Preliminaries.SetTheory.FlatSurjective
import Preliminaries.SheavesOnSpaces.Conormal.RestrictPullback
import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackUnit
import Preliminaries.SitesAndSheaves.Descent.IsStack.FiberIso
import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct
import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty
import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
import SchemeTheory.Descent.FpqcLocalAtTarget
import SchemeTheory.Descent.FpqcQuasiFinite
import SchemeTheory.Descent.LocalOnTarget.Unramified
import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
import SchemeTheory.Descent.MorphismProperty.RingHomPi
import SchemeTheory.Divisors.QuasicoherentExtension.Basic
import SchemeTheory.Divisors.ZeroSchemeFactorization
import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
import SchemeTheory.MorphismsOfSchemes.SheafifyStalk.Basic
import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale
import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
import SchemeTheory.PropertiesOfSchemes.IntegralApproximation.Basic
import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeGeneration
import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.GraphKernelRestriction
import SchemeTheory.Schemes.FactorizationCriterion
import SchemeTheory.TopologiesOnSchemes.Fppf
import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
import SchemeTheory.TopologiesOnSchemes.Fppf.Subcanonical
import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# The category of torsors with an equivariant map to a fixed action

Fix a scheme `S` of a big fppf site, an algebraic space `B` over `S`, a group algebraic space
`G` over `B` and an algebraic space `X` over `B` on which `G` acts.  The category `[[X/G]]` of
Situation 04WL has as objects the quadruples `(U, b, P, φ)` with `U` an object of the big fppf
site of `S`, `b : U ⟶ B` a morphism, `P` an fppf torsor over `U` under `G_U = U ×_{b, B} G`,
and `φ : P ⟶ X` a `G`-equivariant morphism lying over `b`; a morphism `(U, b, P, φ) ⟶
(U', b', P', φ')` is a pair `(f, g)` with `f : U ⟶ U'` over `B` and `g : P ⟶ P'` an
equivariant morphism over `f` identifying `P` with `U ×_{f, U'} P'` and satisfying
`φ = φ' ∘ g`.

The projection `[[X/G]] ⟶ (Sch/S)_fppf` is fibred in groupoids as soon as the projection from
the category of fppf `G`-torsors is, and it is a stack in groupoids for the fppf topology
(Stacks 0370).

## Main definitions

* `AlgebraicGeometry.Space.TorsorObj` is a triple `(U, b, P)`, an object of the category of
  fppf `G`-torsors, with `AlgebraicGeometry.Space.TorsorObj.Hom` its morphisms and
  `AlgebraicGeometry.Space.torsorProjection` its projection to the big fppf site.
* `AlgebraicGeometry.Space.TorsorWithMap` is a quadruple `(U, b, P, φ)`, an object of
  `[[X/G]]`, with `AlgebraicGeometry.Space.TorsorWithMap.Hom` its morphisms,
  `AlgebraicGeometry.Space.TorsorWithMap.forget` the functor forgetting `φ` and
  `AlgebraicGeometry.Space.TorsorWithMap.projection` the projection to the big fppf site.
* `AlgebraicGeometry.Space.familyImage` is the subfunctor of a presheaf generated by the images
  of a family of morphisms into it.
* `AlgebraicGeometry.Space.TorsorObj.toTorsorWithMap` and
  `AlgebraicGeometry.Space.torsorObjToTorsorWithMap`: for the trivial action of `G` on the base,
  an fppf `G`-torsor as an object of `[[B/G]]` and the functor `G-Torsors ⥤ [[B/G]]` it defines.

## Main results

* `AlgebraicGeometry.Space.TorsorWithMap.projection_isStackInGroupoids_unconditional`: the
  projection of `[[X/G]]` is a stack in groupoids for the fppf topology, Stacks 0370.
* `AlgebraicGeometry.Space.glueHom`: a morphism from a presheaf into a sheaf is glued uniquely
  from its restrictions along a family of morphisms whose images cover it locally.
* `AlgebraicGeometry.Space.torsorWithMapEquivTorsorObj` is the equivalence
  `[[B/G]] ≌ G-Torsors` of Stacks 0CQJ, for the trivial action of `G` on the base.

## References

* [Stacks Project, Tag 0370](https://stacks.math.columbia.edu/tag/0370)
* [Stacks Project, Situation 04WL](https://stacks.math.columbia.edu/tag/04WL)
* [Stacks Project, Tag 04US](https://stacks.math.columbia.edu/tag/04US)
* [Stacks Project, Tag 0CKJ](https://stacks.math.columbia.edu/tag/0CKJ)
* [Stacks Project, Tag 0CQJ](https://stacks.math.columbia.edu/tag/0CQJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped MonoidalCategory MonObj

universe u w

namespace AlgebraicGeometry.Space

/-! ### Glueing morphisms out of a presheaf covered by a family -/

section GlueMaps

universe v₁ u₁ t

variable {C : Type u₁} [Category.{v₁} C] {I : Type t}

section Glue

variable {P Q : Cᵒᵖ ⥤ Type w} {Pi : I → Cᵒᵖ ⥤ Type w}

/-- The subfunctor of `P` whose sections over `Z` are those lying in the image of one of a
family of morphisms `Pi i ⟶ P`. -/
def familyImage (p : ∀ i, Pi i ⟶ P) : Subfunctor P where
  obj Z := {x | ∃ i, ∃ y, (p i).app Z y = x}
  map := by
    rintro Z W f x ⟨i, y, rfl⟩
    exact ⟨i, (Pi i).map f y, (p i).naturality_apply f y⟩

/-- A compatible family of morphisms `φ i : Pi i ⟶ Q` is a morphism on the subfunctor generated by
the images of the `p i`. -/
private theorem exists_hom_familyImage (p : ∀ i, Pi i ⟶ P) (φ : ∀ i, Pi i ⟶ Q)
    (hφ : ∀ Z i j (x : (Pi i).obj Z) (y : (Pi j).obj Z),
      (p i).app Z x = (p j).app Z y → (φ i).app Z x = (φ j).app Z y) :
    ∃ a : (familyImage p).toFunctor ⟶ Q, ∀ Z (x : (familyImage p).toFunctor.obj Z) i
      (y : (Pi i).obj Z), (p i).app Z y = x.val → a.app Z x = (φ i).app Z y := by
  let val (Z : Cᵒᵖ) (x : (familyImage p).toFunctor.obj Z) : Q.obj Z :=
    (φ x.property.choose).app Z x.property.choose_spec.choose
  have val_eq (Z : Cᵒᵖ) (x : (familyImage p).toFunctor.obj Z) (i : I) (y : (Pi i).obj Z)
      (hy : (p i).app Z y = x.val) : val Z x = (φ i).app Z y :=
    hφ Z _ i _ y (x.property.choose_spec.choose_spec.trans hy.symm)
  refine ⟨{ app Z := ↾(val Z), naturality Z W f := ?_ }, val_eq⟩
  ext x
  obtain ⟨i, y, hy⟩ := x.property
  change val W ((familyImage p).toFunctor.map f x) = Q.map f (val Z x)
  rw [val_eq Z x i y hy, val_eq W ((familyImage p).toFunctor.map f x) i ((Pi i).map f y)
    (((p i).naturality_apply f y).trans (congrArg (P.map f) hy))]
  exact (φ i).naturality_apply f y

/-- If the images of the `p i` cover `P` locally, then `P` is the sheafification of the subfunctor
they generate. -/
private def toSheafifyFamilyImage (J : GrothendieckTopology C) (p : ∀ i, Pi i ⟶ P)
    (hcover : ∀ Z (x : P.obj (Opposite.op Z)), (familyImage p).sieveOfSection x ∈ J Z) :
    P ⟶ ((familyImage p).sheafify J).toFunctor where
  app Z := ↾fun x => ⟨x, hcover Z.unop x⟩
  naturality Z W f := by ext x; rfl

/-- If the images of the `p i` cover `P` locally, then a morphism from `P` to a sheaf is determined
by its composites with the `p i`. -/
private theorem eq_of_forall_comp_eq (J : GrothendieckTopology C) (p : ∀ i, Pi i ⟶ P)
    (hcover : ∀ Z (x : P.obj (Opposite.op Z)), (familyImage p).sieveOfSection x ∈ J Z)
    (hQ : Presieve.IsSheaf J Q) {ψ ψ' : P ⟶ Q} (h : ∀ i, p i ≫ ψ = p i ≫ ψ') : ψ = ψ' := by
  have hrest : (familyImage p).ι ≫ ψ = (familyImage p).ι ≫ ψ' := by
    ext Z ⟨x, i, y, hy⟩
    subst hy
    exact ConcreteCategory.congr_hom (NatTrans.congr_app (h i) Z) y
  exact congrArg (toSheafifyFamilyImage J p hcover ≫ ·)
    ((familyImage p).to_sheafify_lift_unique hQ (((familyImage p).sheafify J).ι ≫ ψ)
      (((familyImage p).sheafify J).ι ≫ ψ') hrest)

/-- A family of morphisms `p i : Pi i ⟶ P` whose images cover `P` locally for `J` glues
morphisms into a sheaf: a compatible family of morphisms `φ i : Pi i ⟶ Q` comes from a unique
morphism `P ⟶ Q`.  Compatibility is agreement on sections with the same image in `P`. -/
theorem glueHom (J : GrothendieckTopology C)
    (p : ∀ i, Pi i ⟶ P)
    (hcover : ∀ Z (x : P.obj (Opposite.op Z)),
      (familyImage p).sieveOfSection x ∈ J Z)
    (hQ : Presheaf.IsSheaf J Q) (φ : ∀ i, Pi i ⟶ Q)
    (hφ : ∀ Z i j (x : (Pi i).obj Z) (y : (Pi j).obj Z),
      (p i).app Z x = (p j).app Z y → (φ i).app Z x = (φ j).app Z y) :
    ∃! ψ : P ⟶ Q, ∀ i, p i ≫ ψ = φ i := by
  have hQ' := (isSheaf_iff_isSheaf_of_type J Q).1 hQ
  obtain ⟨a, ha⟩ := exists_hom_familyImage p φ hφ
  have hψ i : p i ≫ toSheafifyFamilyImage J p hcover ≫ (familyImage p).sheafifyLift a hQ' =
      φ i := by
    ext Z x
    exact (ConcreteCategory.congr_hom
      (NatTrans.congr_app ((familyImage p).to_sheafifyLift a hQ') Z)
      ⟨(p i).app Z x, i, x, rfl⟩).trans (ha Z ⟨(p i).app Z x, i, x, rfl⟩ i x rfl)
  exact ⟨_, hψ, fun ψ' hψ' ↦ eq_of_forall_comp_eq J p hcover hQ' fun i ↦
    (hψ' i).trans (hψ i).symm⟩

end Glue

end GlueMaps

/-! ### The category of fppf torsors under a group algebraic space -/

section Torsors

end Torsors

end AlgebraicGeometry.Space

end
