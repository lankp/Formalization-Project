/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/FlatFppfRinged.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.HasSheafComposeForget
public import Preliminaries.ModulesOnSites.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.EssentiallySmallSite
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
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothMorphismProperty
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Smooth
public import Mathlib.CategoryTheory.FiberedCategory.Fiber
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Mathlib.CategoryTheory.Bicategory.InducedBicategory
public import Mathlib.Algebra.Group.End
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.PresheafFibredCategory
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Coverings
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal
public import Mathlib.Tactic.CategoryTheory.Bicategory.Basic
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.SmoothLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.SpacesEtaleSite
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import Preliminaries.Categories.FiberedCategory.SliceAsElements
public import Preliminaries.Categories.FiberedInGroupoids.Representability.EquivalenceOverComp
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeRestrict
public import Mathlib.CategoryTheory.Groupoid.Discrete
public import Preliminaries.SitesAndSheaves.Localization.RelocalizeFibre
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Limits.Shapes.BinaryProducts.ProdComparison
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SectionFibre
public import Preliminaries.Categories.FiberedInGroupoids.DiscretePresheaf
public import Preliminaries.Categories.FiberedInGroupoids.OfPresheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Presentation
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseRestriction
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.Bootstrap.Spaces.RepresentableByAlgebraicSpaces
public import Preliminaries.Categories.FiberedCategory.Strictification
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Subobject.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
public import Mathlib.CategoryTheory.Limits.Types.Limits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.Cancellation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartFppfDescent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothFlat
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Equivalence
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.FlatFpqcLocality
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomFpqcLocal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Points
public import Mathlib.Algebra.MvPolynomial.Cardinal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.SmoothLocalAtSource
public import SchemeTheory.Descent.SmoothFpqcLocalAtTarget
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.TwoFibreProductAlgebraicStack
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.SubcategoryRingedTopos
public import Preliminaries.Categories.FiberedCategory.FibreProducts
public import Mathlib.CategoryTheory.MorphismProperty.Limits
public import Mathlib.CategoryTheory.Sites.Continuous
public import Mathlib.CategoryTheory.Sites.Coverage
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.Stacks.StructureSheaf
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedTopoi
public import AlgebraicSpaceTheory.SimplicialSpaces.Sites.SemiRepresentable.Family.Flat
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsEpiFullyFaithful

/-!
# The flat-fppf morphism of ringed topoi (Stacks 0788, `flat_ringed`)

Let `𝒳` be an algebraic stack over `S`. **Stacks 0788** (2)(f) asserts that the morphism of topoi
`g : Sh(𝒳_{flat,fppf}) ⟶ Sh(𝒳_{fppf})` of **Stacks 0788** (2)(a) is a *flat morphism of ringed
topoi* once the flat-fppf site is given the restriction of the fppf structure sheaf: that is,
`g⁻¹𝒪_𝒳 = 𝒪_{𝒳_{flat,fppf}}`, that the resulting morphism of ringed topoi is flat, and that
pullback of modules along it is restriction of modules.

The first two of those three are proved here, the third in
`StacksFrontier.AlgebraicGeometry.Stacks.FlatFppfRingedModules`. The reason the identification of
the inverse image
with the restriction is available at all — rather than merely up to sheafification — is that the
inclusion of the flat objects is *cocontinuous* as well as continuous (**Stacks 0788** (2)), so
the inverse image of `g` is restriction along the inclusion **on the nose**: that is how
`AlgebraicGeometry.Stack.FlatFppf.toposMorphism` is built. Transporting the commutative ring
operations through a geometric inverse image which is restriction leaves the underlying sheaf of
sets untouched, which is
`DCAG.Sheaves.ToposPullback.restrictionCommRingIso`; so `g⁻¹𝒪_𝒳 ≅ 𝒪_{𝒳_{flat,fppf}}` is that
comparison, and it is the identity on sections. Flatness of the morphism of ringed topoi then
follows because its inverse-image structure map is that very isomorphism, and an isomorphism of
sheaves of commutative rings is a flat morphism.

## Main results

* `AlgebraicGeometry.hasSheafCompose_forget_ringCat` and
  `AlgebraicGeometry.hasSheafCompose_forget_commRingCat`: on any site, and for any universe of
  sections, the forgetful functors of rings and of commutative rings preserve the sheaf
  condition.

## Implementation notes

### Where the third assertion is

The third assertion of **Stacks 0788** (2)(f), that *pullback of sheaves of modules along `g` is
restriction of sheaves of modules*, is
`AlgebraicGeometry.Stack.FlatFppf.modulePullbackIso`, in
`StacksFrontier.AlgebraicGeometry.Stacks.FlatFppfRingedModules`. It is kept in a separate module
because the pullback of sheaves of modules sheafifies a tensor product and so asks for
sheafification hypotheses on the flat-fppf site that nothing in this file needs.
`AlgebraicGeometry.Stack.FlatFppf.moduleRestriction` is the restriction functor that assertion
compares the pullback with, and it carries the tag for the same reason
`AlgebraicGeometry.Stack.FlatFppf.structureSheaf` does: it is the object the clause is about.

### The essential smallness of the flat-fppf site, and where it comes from

Every statement of **Stacks 0788** (2)(f) is about the topos of sheaves of sets *at the universe
of the sections of the structure sheaf*, which for `AlgebraicGeometry.Stack.structureSheaf` is one
universe below the objects of the site. The morphism of topoi at that universe needs the right Kan
extension along the inclusion to exist pointwise, and that is exactly a smallness condition on the
site: the declarations from `AlgebraicGeometry.Stack.FlatFppf.toposMorphismOnRings` onwards need
`CategoryTheory.EssentiallySmall.{u} (AlgebraicGeometry.Stack.FlatFppf B S hS 𝒳)`.

It is supplied, not assumed, so those statements are unconditional. It is exactly the condition
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.EssentiallySmallSite` was written to
account for, and the
two declarations of that file reduce it to its inputs: composing
`AlgebraicGeometry.Stack.essentiallySmall_fullSubsite` with
`AlgebraicGeometry.Stack.essentiallySmall_obj` discharges it from essential smallness of the
size-bounded category of schemes — which is
`AlgebraicGeometry.BigFppfSite.essentiallySmall_schemes` of
`AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties`, registered as an instance
in
`Preliminaries.Stacks.Quasicoherent.Descent.Smallness` — together with essential
smallness of each fibre `𝒳(U)` of the stack, which is a descent statement about its smooth
presentation and is
`AlgebraicGeometry.Stack.essentiallySmall_fiber_algebraicStack` of
`StacksFrontier.AlgebraicGeometry.Stacks.FibreEssentialSmallness`. That composition is registered
there as the instance
`AlgebraicGeometry.Stack.essentiallySmall_flatFppf_algebraicStack`, which instance search finds at
each use site below. `AlgebraicGeometry.Stack.FlatFppf.structureSheaf`, the two ringed topoi and
`AlgebraicGeometry.Stack.FlatFppf.moduleRestriction` do not need it at all.

### Which topology, and why nothing here is conditional on the choice

The flat-fppf site carries two descriptions of its topology, and they are *equal*
(`AlgebraicGeometry.Stack.FlatFppf.inclusionTopology_eq_topology`). The statements below use
`AlgebraicGeometry.Stack.FlatFppf.topology`, the one generated by the inherited *chosen* covering
families, since that is the topology **Stacks 0787** puts on the flat-fppf site. Both continuity
and cocontinuity of the inclusion are available there —
`AlgebraicGeometry.Stack.FlatFppf.isContinuous_inclusion_topology` and
`AlgebraicGeometry.Stack.FlatFppf.isCocontinuous_inclusion_topology` — so no choice is being
hedged and no third topology is introduced.

### The two sheaf-condition witnesses

`AlgebraicGeometry.RingedTopos` and `AlgebraicGeometry.RingedToposHom` ask that composing with
`CategoryTheory.forget RingCat`, with `CategoryTheory.forget₂ CommRingCat RingCat` and — for
`DCAG.Sheaves.ToposPullback.restrictionCommRingIso` — with
`CategoryTheory.forget CommRingCat` preserves the sheaf condition. Here the site lives one
universe above the sections, so none of the three is an instance by Mathlib's size-matched
route. All three hold on any site and for any universe of sections: `forget₂ CommRingCat RingCat`
and `forget CommRingCat` preserve limits of every size, and `forget RingCat` is corepresentable,
by the free ring on one generator
(`DCAG.NoncommChangeOfRings.Silver.forgetRingCatCoyonedaIso`), hence preserves every limit it can.
They are stated as theorems and made local instances, following
`DCAG.hasSheafCompose_forget₂_commRingCat`, which records why a global instance would be
harmful.

## References

* [Stacks Project, Tag 04JB](https://stacks.math.columbia.edu/tag/04JB)
* [Stacks Project, Tag 0787](https://stacks.math.columbia.edu/tag/0787)
* [Stacks Project, Tag 0788](https://stacks.math.columbia.edu/tag/0788)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits
open DCAG.Sheaves.ToposPullback DCAG.Sheaves.ToposPushforward

namespace AlgebraicGeometry

universe u v w

/-- On any site, and for any universe of sections, the sheaf condition for `RingCat`-valued
presheaves is preserved by `CategoryTheory.forget RingCat`. No size hypothesis relating the site
to the universe of sections is needed: that functor is corepresentable.

This is a `theorem` rather than an `instance`, for the reason recorded in
`DCAG.hasSheafCompose_forget₂_commRingCat`. -/
theorem hasSheafCompose_forget_ringCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) : J.HasSheafCompose (forget RingCat.{w}) :=
  let := Functor.IsCorepresentable.mk' DCAG.NoncommChangeOfRings.Silver.forgetRingCatCoyonedaIso.{w}
  inferInstance

/-- On any site, and for any universe of sections, the sheaf condition for `CommRingCat`-valued
presheaves is preserved by `CategoryTheory.forget CommRingCat`, which preserves limits of every
size.

This is a `theorem` rather than an `instance`, for the reason recorded in
`DCAG.hasSheafCompose_forget₂_commRingCat`. -/
theorem hasSheafCompose_forget_commRingCat {C : Type u} [Category.{v} C]
    (J : GrothendieckTopology C) : J.HasSheafCompose (forget CommRingCat.{w}) :=
  hasSheafCompose_of_preservesLimitsOfSize J

end AlgebraicGeometry

end
