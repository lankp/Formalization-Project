/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/OpenImmersionChartBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.DenseSubsite.Basic
public import Mathlib.CategoryTheory.Sites.LocallyFullyFaithful
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCover
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmallEtalePushforwardFullyFaithful
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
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
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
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
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import SchemeTheory.Descent.EtaleLocal.UnramifiedLocalAtSource
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.Descent.LocalOnTarget.Unramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.MorphismsOfSchemes.Unramified.Diagonal
public import SchemeTheory.Descent.FpqcQuasiFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteMorphismProperty
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack
public import Preliminaries.Categories.TwoFibreProduct.OverDiagonalBaseChange
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDiagonalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosed
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DiagonalProperTFAE
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Stacks.RelativeDiagonalMonomorphism
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Base change of étale charts along an open immersion is a dense subsite

Let `j : U ⟶ X` be an open immersion of algebraic spaces over a scheme `S`. Base change along
`j` carries an étale scheme chart `V` of `X` to the étale scheme chart `V ×_X U` of `U`
(`AlgebraicGeometry.Space.smallBaseChange`). This file shows that the resulting functor between
the small étale sites is *cover dense* and *locally full*, which by
`AlgebraicGeometry.Space.fullyFaithfulSmallEtalePushforward` makes the direct image of sheaves
along `j` fully faithful. An étale chart `W` of `U` composed with `j` is an étale chart of `X`
whose base change along `j` is isomorphic to `W`.

## Main definitions

* `AlgebraicGeometry.Space.openImmersionChart` and
  `AlgebraicGeometry.Space.openImmersionChartMap`: an étale chart of `U`, and a morphism of
  such, read as an étale chart of `X` and a morphism of such by composing with `j`.
* `AlgebraicGeometry.Space.baseChangeOpenImmersionChartIso`: the resulting isomorphism
  `(W ⟶ U ⟶ X) ×_X U ≅ W` of étale charts of `U`.

## Main results

* `AlgebraicGeometry.Space.smallBaseChange_isCoverDense_of_isOpenImmersion` and
  `AlgebraicGeometry.Space.smallBaseChange_isLocallyFull_of_isOpenImmersion`: chart base change
  along an open immersion is cover dense and locally full for the small étale topology of `U`.
* `AlgebraicGeometry.Space.fullyFaithfulSmallEtaleRestrictionOfIsOpenImmersion` and
  `AlgebraicGeometry.Space.fullyFaithfulSmallEtalePushforwardOfIsOpenImmersion`: restriction
  along chart base change is fully faithful on sheaves with values in any category, and the
  direct image of sheaves of sets along the morphism of small étale topoi of Stacks 03G2,
  part (3) is fully faithful.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 04FV](https://stacks.math.columbia.edu/tag/04FV)
-/

@[expose] public noncomputable section

open CategoryTheory

universe w v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U X : AlgebraicSpaces B S hS} (j : U ⟶ X) (hj : IsOpenImmersion B S hS j.hom)

/-! ### Charts of an open subspace as charts of the ambient space -/

/-- An étale scheme chart `W` of `U`, read as an étale scheme chart of `X` by composing its
structure morphism with the open immersion `j : U ⟶ X`. The underlying object of the big fppf
site of `S` is unchanged; the chart is étale because an open immersion is. -/
abbrev openImmersionChart (W : SmallEtale B S hS U.1) : SmallEtale B S hS X.1 :=
  ⟨CostructuredArrow.mk (W.1.hom ≫ j.hom),
    isEtale_of_isOpenImmersion B S hS hj W.1.left W.1.hom W.2⟩

/-- A morphism of étale charts of `U`, read as a morphism of the étale charts of `X` they
present. The underlying morphism of the big fppf site of `S` is unchanged. -/
def openImmersionChartMap {W W' : SmallEtale B S hS U.1} (k : W ⟶ W') :
    openImmersionChart B S hS j hj W ⟶ openImmersionChart B S hS j hj W' :=
  ObjectProperty.homMk (CostructuredArrow.homMk k.hom.left (by
    change yoneda.map k.hom.left ≫ W'.1.hom ≫ j.hom = W.1.hom ≫ j.hom
    rw [← Category.assoc, CostructuredArrow.w k.hom]))

/-- Base changing along `j` the chart of `X` presented by a chart `W` of `U` returns the
structure morphism of `W`. -/
theorem fst_openImmersionChart_eq (W : SmallEtale B S hS U.1) :
    hj.rep.fst (openImmersionChart B S hS j hj W).1.hom =
      yoneda.map (hj.rep.snd (openImmersionChart B S hS j hj W).1.hom) ≫ W.1.hom := by
  have hmono : Mono j.hom := mono_of_presheaf_isOpenImmersion hj
  refine (cancel_mono j.hom).mp ?_
  rw [hj.rep.w]
  rfl

/-- The projection of the base change along `j` of the chart of `X` presented by a chart `W` of
`U` onto `W` itself. -/
def openImmersionChartProjection (W : SmallEtale B S hS U.1) :
    (smallBaseChange B S hS j hj.rep).obj (openImmersionChart B S hS j hj W) ⟶ W :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (hj.rep.snd (openImmersionChart B S hS j hj W).1.hom)
    (fst_openImmersionChart_eq B S hS j hj W).symm)

/-- The diagonal section of `AlgebraicGeometry.Space.openImmersionChartProjection`, given by
the universal property of the base change applied to the identity of `W`. -/
def openImmersionChartSection (W : SmallEtale B S hS U.1) :
    W ⟶ (smallBaseChange B S hS j hj.rep).obj (openImmersionChart B S hS j hj W) :=
  ObjectProperty.homMk (CostructuredArrow.homMk
    (hj.rep.lift W.1.hom (𝟙 W.1.left) (by simp)) (hj.rep.lift_fst _ _ _))

/-- For an open immersion `j : U ⟶ X`, base changing along `j` the chart of `X` presented by an
étale chart `W` of `U` gives back `W`: the projection
`AlgebraicGeometry.Space.openImmersionChartProjection` is an isomorphism of charts of `U`. -/
def baseChangeOpenImmersionChartIso (W : SmallEtale B S hS U.1) :
    (smallBaseChange B S hS j hj.rep).obj (openImmersionChart B S hS j hj W) ≅ W where
  hom := openImmersionChartProjection B S hS j hj W
  inv := openImmersionChartSection B S hS j hj W
  hom_inv_id := by
    refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hj.rep.hom_ext ?_ ?_))
    · exact (CostructuredArrow.w _).trans (CostructuredArrow.w _).symm
    · change (hj.rep.snd _ ≫ hj.rep.lift _ _ _) ≫ _ = _
      rw [Category.assoc, hj.rep.lift_snd]
      exact (Category.comp_id _).trans (Category.id_comp _).symm
  inv_hom_id :=
    ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hj.rep.lift_snd _ _ _))

/-- The isomorphism of `AlgebraicGeometry.Space.baseChangeOpenImmersionChartIso` is natural in
the chart of `U`. -/
theorem openImmersionChartProjection_naturality {W W' : SmallEtale B S hS U.1} (k : W ⟶ W') :
    (smallBaseChange B S hS j hj.rep).map (openImmersionChartMap B S hS j hj k) ≫
        openImmersionChartProjection B S hS j hj W' =
      openImmersionChartProjection B S hS j hj W ≫ k :=
  ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _
    (smallBaseChange_map_snd B S hS j hj.rep (openImmersionChartMap B S hS j hj k)))

/-! ### Cover density -/

/-- **Cover density of chart base change along an open immersion.** For an open immersion
`j : U ⟶ X` of algebraic spaces over `S`, every étale scheme chart of `U` is, up to
isomorphism, the base change along `j` of an étale scheme chart of `X` — namely of itself, read
as a chart of `X` — so the base-change functor of Stacks 03G2, part (4) is cover dense for the
small étale topology of `U`. -/
theorem smallBaseChange_isCoverDense_of_isOpenImmersion :
    (smallBaseChange B S hS j hj.rep).IsCoverDense (SmallEtale.topology B S hS U.1) := by
  refine ⟨fun W ↦ (SmallEtale.topology B S hS U.1).covering_of_eq_top
    (Sieve.id_mem_iff_eq_top.1 ⟨⟨openImmersionChart B S hS j hj W,
      (baseChangeOpenImmersionChartIso B S hS j hj W).inv,
      (baseChangeOpenImmersionChartIso B S hS j hj W).hom,
      (baseChangeOpenImmersionChartIso B S hS j hj W).inv_hom_id⟩⟩)⟩

/-! ### Local fullness -/

/-- The morphism of étale charts of `X` from the chart presented by `V ×_X U` to `V` itself,
given by the cartesian projection. -/
def openImmersionChartToChart (V : SmallEtale B S hS X.1) :
    openImmersionChart B S hS j hj ((smallBaseChange B S hS j hj.rep).obj V) ⟶ V :=
  ObjectProperty.homMk (CostructuredArrow.homMk (hj.rep.snd V.1.hom) (hj.rep.w V.1.hom).symm)

/-- The base change along `j` of `AlgebraicGeometry.Space.openImmersionChartToChart` is the
projection of `AlgebraicGeometry.Space.openImmersionChartProjection`, hence an isomorphism. -/
theorem smallBaseChange_map_openImmersionChartToChart (V : SmallEtale B S hS X.1) :
    (smallBaseChange B S hS j hj.rep).map (openImmersionChartToChart B S hS j hj V) =
      openImmersionChartProjection B S hS j hj
        ((smallBaseChange B S hS j hj.rep).obj V) := by
  refine ObjectProperty.hom_ext _ (CostructuredArrow.hom_ext _ _ (hj.rep.hom_ext ?_ ?_))
  · exact (CostructuredArrow.w _).trans (CostructuredArrow.w _).symm
  · exact smallBaseChange_map_snd B S hS j hj.rep (openImmersionChartToChart B S hS j hj V)

/-- **The open-immersion analogue of Stacks 04FV.** Let `j : U ⟶ X` be an open immersion of
algebraic spaces over `S`, let `V` and `V'` be étale scheme charts of `X` and let `φ` be a
morphism over `U` between their base changes along `j`. Then there is an étale chart `W` of `X`
and a morphism of charts `a : W ⟶ V` whose base change along `j` is an isomorphism and which
lies in the image sieve of `φ`. -/
theorem exists_isIso_smallBaseChange_map_of_isOpenImmersion (V V' : SmallEtale B S hS X.1)
    (φ : (smallBaseChange B S hS j hj.rep).obj V ⟶
      (smallBaseChange B S hS j hj.rep).obj V') :
    ∃ (W : SmallEtale B S hS X.1) (a : W ⟶ V),
      IsIso ((smallBaseChange B S hS j hj.rep).map a) ∧
        ((smallBaseChange B S hS j hj.rep).imageSieve φ).arrows a := by
  refine ⟨openImmersionChart B S hS j hj ((smallBaseChange B S hS j hj.rep).obj V),
    openImmersionChartToChart B S hS j hj V, ?_,
    openImmersionChartMap B S hS j hj φ ≫ openImmersionChartToChart B S hS j hj V', ?_⟩
  · rw [smallBaseChange_map_openImmersionChartToChart]
    exact (baseChangeOpenImmersionChartIso B S hS j hj
      ((smallBaseChange B S hS j hj.rep).obj V)).isIso_hom
  · rw [Functor.map_comp, smallBaseChange_map_openImmersionChartToChart,
      openImmersionChartProjection_naturality,
      smallBaseChange_map_openImmersionChartToChart]

/-- **Local fullness of chart base change along an open immersion.** For an open immersion
`j : U ⟶ X` of algebraic spaces over `S`, a morphism over `U` between the base changes of two
étale scheme charts of `X` is, locally on the source, the base change of a morphism of charts
of `X`. -/
theorem smallBaseChange_isLocallyFull_of_isOpenImmersion :
    (smallBaseChange B S hS j hj.rep).IsLocallyFull (SmallEtale.topology B S hS U.1) := by
  refine ⟨fun {V V'} φ ↦ ?_⟩
  obtain ⟨W, a, hiso, ha⟩ :=
    exists_isIso_smallBaseChange_map_of_isOpenImmersion B S hS j hj V V' φ
  refine (SmallEtale.topology B S hS U.1).covering_of_eq_top (Sieve.id_mem_iff_eq_top.1 ?_)
  simpa only [IsIso.inv_hom_id] using
    (((smallBaseChange B S hS j hj.rep).imageSieve φ).functorPushforward
      (smallBaseChange B S hS j hj.rep)).downward_closed
        (Sieve.image_mem_functorPushforward (smallBaseChange B S hS j hj.rep)
          ((smallBaseChange B S hS j hj.rep).imageSieve φ) ha)
        (inv ((smallBaseChange B S hS j hj.rep).map a))

/-! ### Full faithfulness of the direct image -/

/-- **The direct image of sheaves of sets along an open immersion of algebraic spaces is fully
faithful.** This is the open-immersion analogue of part (1) of Stacks 04E5: the direct image of
the morphism of small étale topoi of Stacks 03G2, part (3) is fully faithful. -/
def fullyFaithfulSmallEtalePushforwardOfIsOpenImmersion :
    (smallToposMorphismTypeU B S hS j).pushforward.FullyFaithful :=
  fullyFaithfulSmallEtalePushforward B S hS j hj.rep
    (smallBaseChange_isCoverDense_of_isOpenImmersion B S hS j hj)
    (smallBaseChange_isLocallyFull_of_isOpenImmersion B S hS j hj)

end AlgebraicGeometry.Space

end
