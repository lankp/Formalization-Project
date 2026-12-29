/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/SmoothMonomorphismOpenImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Constructions.EpiMono
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import SchemeTheory.MorphismsOfSchemes.Etale.OpenImmersionCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Monomorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsInducingTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteSeparatedRepresentable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothFpqcLocalAtTarget
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothSourceLocalityTransfer
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UnramifiedMonoCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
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
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.ImmersionBaseChange
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeNormalization
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import Mathlib.CategoryTheory.ObjectProperty.ClosedUnderIsomorphisms
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack

/-!
# Smooth monomorphisms are open immersions

A monomorphism of algebraic spaces over `S` which is smooth is an open immersion, and a
1-morphism of algebraic stacks over `S` which is a monomorphism in the sense of **Stacks 04ZW**
and smooth in the sense of **Stacks 04XB** is an open immersion in the sense of part (1) of
**Stacks 04YL**.

For schemes this is **Stacks 025G**: a flat monomorphism which is locally of finite presentation
is an open immersion. A smooth morphism is flat and locally of finite presentation, so the
scheme-level statement is immediate from that tag; the content of this file is the passage to
algebraic spaces and then to algebraic stacks.

## Main results

* `AlgebraicGeometry.Space.relativelyRepresentable_of_mono_of_isLocallyOfFiniteType`: such a
  monomorphism is representable by schemes.
* `AlgebraicGeometry.Space.isOpenImmersion_of_isSmooth_of_mono`: a smooth monomorphism of
  algebraic spaces over `S` is an open immersion.
* `AlgebraicGeometry.Space.isOpenImmersion_of_isEtale_of_mono`: the same for an étale
  monomorphism, étaleness of a chart diagram implying smoothness.

## Implementation notes

The three inputs that make the space-level statement work are the following.

*Representability.* `AlgebraicGeometry.Space.IsOpenImmersion` (**Stacks 02YU**, part (1)) is the
relative morphism property of `CategoryTheory.MorphismProperty.presheaf` at open immersions of
schemes, so it asserts in particular that the morphism is representable by schemes. That is not
automatic for a morphism of algebraic spaces, and it is exactly where the monomorphism
hypothesis is used a first time: a monomorphism locally of finite type is separated and locally
quasi-finite (**Stacks 0463**), and a separated locally quasi-finite morphism of algebraic
spaces is representable by schemes (**Stacks 0418**). Smoothness supplies local finite type
(**Stacks 06MH**).

*Smoothness on every represented base change.* `AlgebraicGeometry.Space.IsSmooth`
(**Stacks 03ZC**, part (1)) is the every-étale-chart condition, which is not literally a
statement about represented base changes. The passage is **Stacks 02WZ**,
`AlgebraicGeometry.presheaf_inverseImage_iff_atlas_snd`: for a representable morphism, a
base-change stable, fppf local property holds on every represented base change as soon as it
holds on the base change along one surjective étale chart of the target. The chart used is the
one the representability provides: the represented base change of the morphism along a scheme
atlas of the target is a commuting square of étale charts, its left-hand leg being the base
change of the atlas, so the chart condition applies to it directly. Fppf locality of smoothness
is **Stacks 02VL** read through
`CategoryTheory.MorphismProperty.IsLocalAtTarget.of_le`.

*Monomorphy on every represented base change.* Monomorphy of a morphism of algebraic spaces is
monomorphy of the underlying morphism of presheaves, which passes to any base change, and the
Yoneda embedding reflects monomorphisms, so each represented base change is a monomorphism of
the big fppf category over `S`. To read it as a monomorphism of schemes one uses that
`AlgebraicGeometry.BigFppfOver.toScheme` preserves fibre products, hence monomorphisms.

At the level of algebraic stacks all three notions involved — smoothness in the sense of
Stacks 04XB, monomorphy in the sense of Stacks 04ZW, and open immersion in the sense of part (1)
of Stacks 04YL — quantify over the same data: a scheme-valued point of the target and an
algebraic space representing the base change along it. So the stack-level statement is the
space-level one applied to each of those algebraic spaces, the two readings of monomorphy being
exchanged by `AlgebraicGeometry.Space.mono_hom_iff_mono` (**Stacks 042M**).

Both readings of smoothness of a 1-morphism of algebraic stacks are covered. The Stacks 04XB
relative one, `AlgebraicGeometry.Stack.IsRelativelySmooth`, is what the proof consumes; the
smooth-diagram one of **Stacks 075U**,
`AlgebraicGeometry.Stack.AlgebraicStacks.IsSmooth`, reduces to it by **Stacks 06FM**, whose
hypotheses are discharged for smoothness — smooth locality on the source and target is
**Stacks 06FC** and the two instance hypotheses are **Stacks 03ZE** and **Stacks 0429**. So
neither statement carries a hypothesis on the property.

## References

* [Stacks Project, Tag 025G](https://stacks.math.columbia.edu/tag/025G)
* [Stacks Project, Tag 02VL](https://stacks.math.columbia.edu/tag/02VL)
* [Stacks Project, Tag 02WZ](https://stacks.math.columbia.edu/tag/02WZ)
* [Stacks Project, Tag 02YU](https://stacks.math.columbia.edu/tag/02YU)
* [Stacks Project, Tag 03XX](https://stacks.math.columbia.edu/tag/03XX)
* [Stacks Project, Tag 03ZC](https://stacks.math.columbia.edu/tag/03ZC)
* [Stacks Project, Tag 03ZE](https://stacks.math.columbia.edu/tag/03ZE)
* [Stacks Project, Tag 0418](https://stacks.math.columbia.edu/tag/0418)
* [Stacks Project, Tag 0429](https://stacks.math.columbia.edu/tag/0429)
* [Stacks Project, Tag 042M](https://stacks.math.columbia.edu/tag/042M)
* [Stacks Project, Tag 0463](https://stacks.math.columbia.edu/tag/0463)
* [Stacks Project, Tag 04XB](https://stacks.math.columbia.edu/tag/04XB)
* [Stacks Project, Tag 04YL](https://stacks.math.columbia.edu/tag/04YL)
* [Stacks Project, Tag 04ZW](https://stacks.math.columbia.edu/tag/04ZW)
* [Stacks Project, Tag 06FC](https://stacks.math.columbia.edu/tag/06FC)
* [Stacks Project, Tag 06FM](https://stacks.math.columbia.edu/tag/06FM)
* [Stacks Project, Tag 06MH](https://stacks.math.columbia.edu/tag/06MH)
* [Stacks Project, Tag 075U](https://stacks.math.columbia.edu/tag/075U)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u w

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- A monomorphism of algebraic spaces over `S` which is locally of finite type is representable
by schemes: it is separated and locally quasi-finite by **Stacks 0463**, and **Stacks 0418**
then applies. -/
theorem relativelyRepresentable_of_mono_of_isLocallyOfFiniteType (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hft : IsLocallyOfFiniteType B S hS f) (hmono : Mono f) :
    yoneda.relativelyRepresentable f :=
  have h := isSeparated_isLocallyQuasiFinite_of_isLocallyOfFiniteType_mono B S hS f ⟨hft, hmono⟩
  relativelyRepresentable_of_isLocallyQuasiFinite_isSeparated B S hS f hX hY h.2 h.1

/-- **A smooth monomorphism of algebraic spaces over `S` is an open immersion.**

The morphism is representable by schemes, being a monomorphism locally of finite type
(**Stacks 0463** and **Stacks 0418**). Every represented base change of it is then a smooth
morphism of schemes — the every-étale-chart form of smoothness gives this on the base change
along one scheme atlas of the target, and **Stacks 02WZ** spreads it to all of them, smoothness
being stable under base change and fppf local on the base — and is a monomorphism of schemes,
monomorphy of presheaves passing to base changes and the forgetful functor to schemes
preserving fibre products. A flat monomorphism of schemes which is locally of finite
presentation is an open immersion, **Stacks 025G**. -/
theorem isOpenImmersion_of_isSmooth_of_mono (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hsm : IsSmooth B S hS f) (hmono : Mono f) :
    IsOpenImmersion B S hS f := by
  have := hmono
  have hft : IsLocallyOfFiniteType B S hS f := isLocallyOfFiniteType_of_isSmooth B S hS hsm
  have hrep : yoneda.relativelyRepresentable f :=
    relativelyRepresentable_of_mono_of_isLocallyOfFiniteType B S hS f hX hY hft hmono
  have _hlocal : MorphismProperty.IsLocalAtTarget
      (@Smooth.{u} : MorphismProperty Scheme.{u}) Scheme.fppfPrecoverage :=
    MorphismProperty.IsLocalAtTarget.of_le Scheme.fppfPrecoverage_le_fpqcPrecoverage
  have _hetbc := MorphismProperty.relative_isStableUnderBaseChange (F := yoneda)
    (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))
  obtain ⟨U, q, hqSurj, hqEtale⟩ := hY.exists_atlas
  have hsmrel : (MorphismProperty.presheaf (MorphismProperty.inverseImage
      (@Smooth.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS))) f := by
    rw [presheaf_inverseImage_iff_atlas_snd B S hS
      (@Smooth.{u} : MorphismProperty Scheme.{u}) f hrep U q hqSurj hqEtale]
    refine hsm _ _ (hrep.fst q) q (hrep.snd q) ?_ hqEtale (hrep.isPullback q).w.symm
    exact MorphismProperty.IsStableUnderBaseChange.of_isPullback
      (hrep.isPullback q).flip hqEtale
  refine ⟨hrep, fun a b g fst snd sq => ?_⟩
  have _hsmg : Smooth ((BigFppfOver.toScheme B S hS).map snd) := hsmrel.property g fst snd sq
  have : Mono (yoneda.map snd) := sq.mono_snd_of_mono
  have : Mono snd := Functor.mono_of_mono_map yoneda inferInstance
  have : Mono ((BigFppfOver.toScheme B S hS).map snd) := mono_toScheme_map B S hS snd
  change _root_.AlgebraicGeometry.IsOpenImmersion ((BigFppfOver.toScheme B S hS).map snd)
  exact IsOpenImmersion.of_flat_of_mono _

/-- **An étale monomorphism of algebraic spaces over `S` is an open immersion.** An étale
morphism of algebraic spaces is smooth, so this is
`AlgebraicGeometry.Space.isOpenImmersion_of_isSmooth_of_mono`. -/
theorem isOpenImmersion_of_isEtale_of_mono (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (het : IsEtale B S hS f) (hmono : Mono f) :
    IsOpenImmersion B S hS f :=
  isOpenImmersion_of_isSmooth_of_mono B S hS f hX hY (isSmooth_of_isEtale B S hS hY het) hmono

end Space

end AlgebraicGeometry

end
