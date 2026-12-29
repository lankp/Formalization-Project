/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupSpaces/TorsorsWithEquivariantMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Types.Pullbacks
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Grp
public import Mathlib.CategoryTheory.Monoidal.Internal.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Internal.Types.Basic
public import AlgebraicSpaceTheory.Bootstrap.Spaces.CoveringAlgebraic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import SchemeTheory.TopologiesOnSchemes.Syntomic.Coverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.Zariski
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Categories.FibredOneMorphism
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
import Mathlib.CategoryTheory.Sites.Subcanonical
import Mathlib.CategoryTheory.Sites.SubcanonicalOver
import Preliminaries.Categories.FiberedInGroupoids
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
import Mathlib.CategoryTheory.Sites.LocallySurjective
import SchemeTheory.TopologiesOnSchemes.Fppf
import Mathlib.CategoryTheory.Comma.Over.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Algebra.Order.Floor.Extended
import Mathlib.Algebra.Order.Interval.Basic
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.Analysis.SpecialFunctions.Bernstein
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.CategoryTheory.Sites.Descent.IsStack
import Mathlib.CategoryTheory.Sites.SheafHom
import Mathlib.Combinatorics.Enumerative.DyckWord
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
import Mathlib.Data.NNRat.Floor
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Geometry.Euclidean.Altitude
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.NumberTheory.Height.Projectivization
import Mathlib.NumberTheory.LucasLehmer
import Mathlib.NumberTheory.SelbergSieve
import Mathlib.RingTheory.Radical.NatInt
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
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi
import Mathlib.CategoryTheory.Sites.Over
import Preliminaries.SitesAndSheaves.Localization.SheavesOverRepresentable
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductInclusion
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.FppfCoverings
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoveringSieveDescent
import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
import Preliminaries.SitesAndSheaves.Pretopology.CombinatorialEquivalence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcMorphismDescent
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RelativeMorphism
import Preliminaries.SitesAndSheaves.Descent.IsStack.FiberIso
import Preliminaries.Categories.TwoFibreProductOver
import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
import Mathlib.CategoryTheory.FiberedCategory.Fiber
import Mathlib.CategoryTheory.FiberedCategory.Fibered
import Preliminaries.SitesAndSheaves.Hypercover.ZeroOver
import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.SeparatedQuasiFiniteDescent
import AlgebraicSpaceTheory.Bootstrap.Spaces.Representable.Bootstrap.FlatRelationQuotient
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteLocallyFreeFiniteFlat
import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ChangeOfBigSite
import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import SchemeTheory.Descent.MorphismProperty.FaithfullyFlatRing
import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.FinitePresentation
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
import SchemeTheory.Descent.MorphismProperty.RingHomPi
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.MorphismsToAlgebraicSpaces
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Sheaf
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.GroupoidInSpaces.Basic
import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidInSpaces.PointwiseBaseChange
import Mathlib.CategoryTheory.Sites.LocallyInjective
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Etale
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FinitePresentation
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.BinaryProducts
import Mathlib.CategoryTheory.MorphismProperty.Limits
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.FpqcCoveringBaseChange
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FpqcOpenSubspaceDescent
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCover
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
import AlgebraicSpaceTheory.Bootstrap.Spaces.Quotients.CoveringMap
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedDiagonal
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBaseChange
import Preliminaries.Categories.FiberedCategory.OfPresheaf
import Preliminaries.Categories.FiberedInGroupoids.Representability.Criterion
import Preliminaries.Categories.FiberedInGroupoids.TwoCategory
import Mathlib.CategoryTheory.Adjunction.Basic
import Mathlib.CategoryTheory.FiberedCategory.HomLift
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Limits.Shapes.Terminal
import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
import Mathlib.CategoryTheory.FiberedCategory.Cartesian
import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
import Preliminaries.Categories.FiberedCategory.SliceAsElements
import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
import Mathlib.CategoryTheory.Groupoid.Discrete
import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
import Preliminaries.Categories.FiberedCategory.Strictification
import Mathlib.CategoryTheory.Sites.Pullback
import Mathlib.CategoryTheory.Subobject.Basic
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
import Preliminaries.Stacks.FiberedCategory.Inertia
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Unramified
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Types.Limits
import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import SchemeTheory.Descent.FpqcLocalAtTarget
import SchemeTheory.Descent.LocalOnTarget.Unramified
import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
import SchemeTheory.Descent.FpqcQuasiFinite
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack
import Preliminaries.Categories.TwoFibreProduct.OverDiagonalBaseChange
import Mathlib.CategoryTheory.MorphismProperty.Representable
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
import SchemeTheory.GroupoidSchemes.Spaces.EquivalenceRelations
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.RelationsOverSpace
import AlgebraicSpaceTheory.Bootstrap.Spaces.EtaleSheafSpaceCoverCriterion
import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentabilityCriteria
import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FinitePresentationFpqcLocalAtTarget
import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
import Mathlib.CategoryTheory.ShrinkYoneda
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
import Mathlib.CategoryTheory.Limits.Constructions.BinaryProducts
import Preliminaries.Categories.Pullback
import AlgebraicSpaceTheory.AlgebraicSpaces.Stacks.PresheafRepresentability
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.EtaleChartSmallerBase
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FiniteTypeStackSmall
import Mathlib.CategoryTheory.Quotient
import Preliminaries.SitesAndSheaves.Stackification.UniversalProperty
import Mathlib.CategoryTheory.Limits.Shapes.FiniteLimits
import Mathlib.CategoryTheory.Sites.CartesianMonoidal
import Preliminaries.SetTheory.Coverings
import Preliminaries.SetTheory.FlatSurjective
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductAlgebraic
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductPullback
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.CoproductSheaf
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PresentationSizeBounds
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Glueing.SmallSite
import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrictProduct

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
* `AlgebraicGeometry.Space.glueHom` and
  `AlgebraicGeometry.Space.hom_ext_of_familyImage_cover`: a morphism from a presheaf into a
  sheaf is glued from, and determined by, its restrictions along a family of morphisms whose
  images cover it locally; `AlgebraicGeometry.Space.familyImage_cover` is the covering
  criterion for a family of cartesian squares over a covering family of the base.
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
  classical
  let R := familyImage p
  let val (Z : Cᵒᵖ) (x : R.toFunctor.obj Z) : Q.obj Z :=
    (φ x.property.choose).app Z x.property.choose_spec.choose
  have val_eq (Z : Cᵒᵖ) (x : R.toFunctor.obj Z) (i : I) (y : (Pi i).obj Z)
      (hy : (p i).app Z y = x.val) : val Z x = (φ i).app Z y :=
    hφ Z _ i _ y (x.property.choose_spec.choose_spec.trans hy.symm)
  let a : R.toFunctor ⟶ Q :=
    { app Z := ↾(val Z)
      naturality Z W f := by
        ext x
        obtain ⟨i, y, hy⟩ := x.property
        change val W (R.toFunctor.map f x) = Q.map f (val Z x)
        rw [val_eq Z x i y hy]
        rw [val_eq W (R.toFunctor.map f x) i ((Pi i).map f y)
          (by
            change (p i).app W ((Pi i).map f y) = P.map f x.val
            rw [← hy]
            exact (p i).naturality_apply f y)]
        exact (φ i).naturality_apply f y }
  let b : P ⟶ (R.sheafify J).toFunctor :=
    { app Z := ↾fun x => ⟨x, hcover Z.unop x⟩
      naturality Z W f := by ext x; rfl }
  have hb : b ≫ (R.sheafify J).ι = 𝟙 P := rfl
  have hQ' := (isSheaf_iff_isSheaf_of_type J Q).1 hQ
  let ψ := b ≫ R.sheafifyLift a hQ'
  have hψ (Z : Cᵒᵖ) (x : R.toFunctor.obj Z) : ψ.app Z x.val = val Z x :=
    ConcreteCategory.congr_hom
      (NatTrans.congr_app (R.to_sheafifyLift a hQ') Z) x
  refine ⟨ψ, ?_, ?_⟩
  · intro i
    ext Z x
    exact (hψ Z ⟨(p i).app Z x, i, x, rfl⟩).trans
      (val_eq Z ⟨(p i).app Z x, i, x, rfl⟩ i x rfl)
  · intro ψ' hψ'
    have hrest : R.ι ≫ ψ' = R.ι ≫ ψ := by
      ext Z x
      obtain ⟨i, y, hy⟩ := x.property
      change ψ'.app Z x.val = ψ.app Z x.val
      rw [hψ Z x, val_eq Z x i y hy, ← hy]
      exact ConcreteCategory.congr_hom (NatTrans.congr_app (hψ' i) Z) y
    have he : (R.sheafify J).ι ≫ ψ' = (R.sheafify J).ι ≫ ψ :=
      R.to_sheafify_lift_unique hQ' _ _ hrest
    simpa only [← Category.assoc, hb, Category.id_comp] using congrArg (b ≫ ·) he

end Glue

end GlueMaps

/-! ### The category of fppf torsors under a group algebraic space -/

section Torsors

local instance (priority := high) hasPullbacks_presheaf_torsorsWithEquivariantMap
    {𝒞 : BigFppfSite.{u}} {S : Scheme.{u}} {hS : 𝒞.Contains S} :
    HasPullbacks ((BigFppfOver 𝒞 S hS)ᵒᵖ ⥤ Type u) :=
  Limits.functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_torsorsWithEquivariantMap
    {𝒞 : BigFppfSite.{u}} {S : Scheme.{u}} {hS : 𝒞.Contains S}
    {X Y Z : (BigFppfOver 𝒞 S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  hasPullbacks_presheaf_torsorsWithEquivariantMap.has_limit _

end Torsors

end AlgebraicGeometry.Space

end
