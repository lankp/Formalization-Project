/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedZariskiModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.NatIsoSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModulePullbackBaseChange
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.Descent.AssociatedModule.ObjectRestriction
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence
public import SchemeTheory.Descent.QuasiCoherent.DescentData
public import Preliminaries.ModulesOnSites.Presheaf.InternalHomSections
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Fppf.Precoverage
public import Preliminaries.ModulesOnSites.Sheaf.IteratedSlice
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Mathlib.CategoryTheory.Sites.CoverLifting
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Products
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackContinuous
public import SchemeTheory.Descent.QuasiCoherent.SigmaSummands
public import SchemeTheory.Descent.AssociatedModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartCorrespondenceComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleBaseChangeChartUnit
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapChart
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRingedToposHom
public import Mathlib.CategoryTheory.Sites.InducedTopology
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
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleTwoIsoAtlasReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackCompCoherence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChangeComp
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Preliminaries.ModulesOnSites.Sheaf.PullbackEssentiallySmall
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.CategoryTheory.Sites.DenseSubsite.InducedTopology
public import Mathlib.CategoryTheory.Sites.Equivalence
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
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Comma.Over.Basic
public import Preliminaries.Categories.FiberedInGroupoids
public import Preliminaries.SitesAndSheaves.Descent.IsStack.PullbackFiberComp
public import Preliminaries.Stacks.Sites.Stack.InheritedSite
public import Mathlib.CategoryTheory.FiberedCategory.BasedCategory
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.Stacks.StructureSheaf
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Pullbacks
public import Mathlib.CategoryTheory.Sites.Pullback
public import Preliminaries.SitesAndSheaves.Localization.Relocalize
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.Descent.BaseSites
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Functor.Flat
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallToBigTopos
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import Mathlib.CategoryTheory.Adjunction.CompositionIso
public import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
public import Preliminaries.ModulesOnSites.Presheaf.PushforwardIndexIso
public import Preliminaries.Categories.Adjunction.UniqueComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Grothendieck
public import Mathlib.CategoryTheory.Sites.Coverage
public import Preliminaries.SitesAndSheaves.Pretopology.SmallSubsite
public import Mathlib.CategoryTheory.Bicategory.Functor.LocallyDiscrete
public import Mathlib.CategoryTheory.FiberedCategory.Grothendieck
public import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
public import Preliminaries.SitesAndSheaves.MorphismOfSites
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.Tactic.CategoryTheory.Slice
public import Mathlib.Algebra.Category.Grp.Basic
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.PUnit
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Stacks.Quasicoherent.SmallEtaleRestrictModulePullback

/-!
# The quasi-coherent module on the scheme underlying a representable algebraic space

Let `B` be a big fppf site containing a scheme `S` and let `U` be an object of the big fppf
category over `S`.  A quasi-coherent `𝒪`-module on the small étale site of the representable
algebraic space `yoneda.obj U` becomes a quasi-coherent module on the small étale site of the
scheme underlying `U` by `AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`, and
then a quasi-coherent `AlgebraicGeometry.Scheme.Modules` on that scheme by restriction to its
small Zariski site, the right adjoint of `𝓕 ↦ 𝓕^a` of Stacks 03DX (2).  This file builds that
passage and identifies it with pullback along the underlying morphism of schemes:

`r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}`

for `g : T' ⟶ T` of the big fppf category and `φ` the morphism of representable algebraic spaces
it represents.  The two factors are
`AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso` for the restriction and
`AlgebraicGeometry.Space.representedModulePullbackIso` for the identification of the small étale
sites, so the comparison is a composite of named isomorphisms and no functor is inverted.

This is the object half of the transport that carries a descent datum of quasi-coherent modules
relative to a family of *representable* algebraic spaces to a quasi-coherent descent datum
relative to the underlying family of schemes, where the effectivity half of Stacks 023T
(`AlgebraicGeometry.QuasicoherentDescentData.isEffective_fpqcPrecoverage`) can consume it.

## Main definitions

* `AlgebraicGeometry.Space.representedZariskiModule`: the module on the scheme underlying `U` of
  an `𝒪`-module on the small étale site of `yoneda.obj U`.
* `AlgebraicGeometry.Space.representedZariskiModulePullbackIso`: **the comparison
  `r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}`.**

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleInverse`: a quasi-coherent
  `𝒪`-module on the small étale site of `yoneda.obj U` is quasi-coherent on the small étale site
  of the scheme underlying `U`.
* `AlgebraicGeometry.Space.isQuasicoherentOnSite_modulePullback_representedSpaceMap`: **the
  inverse image of Stacks 03LU of a quasi-coherent module along a morphism of representable
  algebraic spaces is quasi-coherent.**  The corresponding statement for an arbitrary morphism of
  algebraic spaces is not in the library; for a *representable* morphism it follows from the
  square of `AlgebraicGeometry.Space.representedModulePullbackIso` and
  `AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_pullback`.

## Implementation notes

Composition in the category of `𝒪`-modules is a projection of the `SheafOfModules` instance, so
a step that unfolds it underneath a `≫` is unaffordable; the comparison is therefore accompanied
by `AlgebraicGeometry.Space.representedZariskiModulePullbackIso_hom`, an equation whose two sides
are the same term, and every consumer rewrites with that rather than unfolding the definition.

`AlgebraicGeometry.Space.representedModulePullbackIso_comp_inv` is proved from the pairwise
coherence `AlgebraicGeometry.Space.representedModulePullbackIso_comp` read at one module, by
cancelling the two isomorphisms on the left against their inverses; the two isomorphisms are
reassociated into `CategoryTheory.Functor.mapIso` of the square's component by an ascribed
equation, for the same reason — `CategoryTheory.Iso.inv_hom_id_assoc` has to see one and the same
isomorphism on both sides of the cancellation, and it cannot be asked to unfold a pullback of
modules to find it.

**No associativity pentagon enters.**  The coherence used is the pairwise one, at two composable
morphisms; the inverse arrows are what a transport reads, and solving for them does not change
how many comparisons are contracted at once.

The composition law pastes
`AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_comp` with
`AlgebraicGeometry.Space.representedModulePullbackIso_comp_inv`, glued by
`AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso_naturality`.  Each input is restated
as an ascribed hypothesis before it is used: the scheme underlying an object of the big fppf
category over `S` has two spellings — `(BigFppfOver.toScheme B S hS).obj T'` and
`B.inclusion.obj ((BigFppfOver.forget B S hS).obj T')` — and `CategoryTheory.Functor.comp` is not
reducible, so a lemma whose statement has been normalised to the second spelling does not match a
goal in the first.  Ascribing each input in the goal's spelling, and whiskering it with the
remaining morphism by hand rather than through `reassoc_of%` (which normalises the spelling
away), keeps every rewrite syntactic.

No `stacks` attribute is registered.  Stacks 03LU is tagged where
`AlgebraicGeometry.Space.modulePullback` is built, Stacks 03DX (2) where its clauses are proved,
and Stacks 03G9 where quasi-coherence on an algebraic space is defined; what is added here is
their composite, which is a step in the proof of Stacks 04W8 and not a clause of any of them.

## References

* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 04W8](https://stacks.math.columbia.edu/tag/04W8)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **A quasi-coherent `𝒪`-module on the small étale site of `yoneda.obj U` is quasi-coherent on
the small étale site of the scheme underlying `U`.**  The two correspond under
`AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`, which preserves and reflects
quasi-coherence by `AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleModule_iff`;
the counit of the equivalence carries the hypothesis across. -/
public theorem isQuasicoherentOnSite_representedSmallEtaleInverse (U : BigFppfOver B S hS)
    (F : SheafOfModules.{u} (representedStructureRingSheaf B S hS U))
    (hF : F.IsQuasicoherentOnSite) :
    ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj F).IsQuasicoherentOnSite :=
  (isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS U _).1
    (SheafOfModules.IsQuasicoherentOnSite.of_iso
      ((representedSmallEtaleModuleEquivalence B S hS U).counitIso.app F).symm hF)

/-- **The module on the scheme underlying `U` of an `𝒪`-module on the small étale site of the
representable algebraic space `yoneda.obj U`.**  Read the module on the small étale site of the
scheme underlying `U` through
`AlgebraicGeometry.Space.representedSmallEtaleModuleEquivalence`, then restrict it to the small
Zariski site of that scheme along the right adjoint of `𝓕 ↦ 𝓕^a`.

For a quasi-coherent module this is quasi-coherent, by
`AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule` together with
`AlgebraicGeometry.Space.isQuasicoherentOnSite_representedSmallEtaleInverse`. -/
public noncomputable abbrev representedZariskiModule (U : BigFppfOver B S hS)
    (F : SheafOfModules.{u} (representedStructureRingSheaf B S hS U)) :
    ((BigFppfOver.toScheme B S hS).obj U).Modules :=
  (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
      ((BigFppfOver.toScheme B S hS).obj U) U.left.property).obj
    ((representedSmallEtaleModuleEquivalence B S hS U).inverse.obj F)

section Represented

variable {T' T : BigFppfOver B S hS} (g : T' ⟶ T)
  (hg : yoneda.relativelyRepresentable (yoneda.map g))

include hg in
/-- **The inverse image of Stacks 03LU of a quasi-coherent module along a morphism of
representable algebraic spaces is quasi-coherent.**

Read through `AlgebraicGeometry.Space.representedModulePullbackIso` the inverse image is pullback
along the morphism of small étale ringed sites of the underlying morphism of schemes, and that
preserves quasi-coherence by
`AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_pullback`. -/
public theorem isQuasicoherentOnSite_modulePullback_representedSpaceMap
    (F : SheafOfModules.{u} (representedStructureRingSheaf B S hS T))
    (hF : F.IsQuasicoherentOnSite) :
    ((modulePullback B S hS (representedSpaceMap B S hS g)).obj F).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((representedSmallEtaleModuleEquivalence B S hS T').counitIso.app _)
    ((isQuasicoherentOnSite_representedSmallEtaleModule_iff B S hS T' _).2
      (SheafOfModules.IsQuasicoherentOnSite.of_iso
        ((representedModulePullbackIso B S hS g hg).app F).symm
        (_root_.AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_pullback
          (associatedBigEtaleSite B) g.left _
          (isQuasicoherentOnSite_representedSmallEtaleInverse B S hS T F hF))))

/-- **The module on the scheme underlying `U` commutes with inverse images.**  For `g : T' ⟶ T`
of the big fppf category over `S`, with `r` the underlying morphism of schemes and `φ` the
morphism of representable algebraic spaces represented by `g`, and for a quasi-coherent
`𝒪`-module `F` on the small étale site of `yoneda.obj T`,

`r^*(F|_{T_Zar}) ≅ (φ^*F)|_{T'_Zar}`.

It is `AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso` at the module `F` becomes on
the small étale site of the scheme underlying `T`, followed by the restriction of the square
`AlgebraicGeometry.Space.representedModulePullbackIso` of that site against the small étale site
of `yoneda.obj T`. -/
public noncomputable def representedZariskiModulePullbackIso
    (F : SheafOfModules.{u} (representedStructureRingSheaf B S hS T))
    (hF : F.IsQuasicoherentOnSite) :
    (Scheme.Modules.pullback
          (_root_.AlgebraicGeometry.SmallEtale.schemeHom (associatedBigEtaleSite B) g.left)).obj
        (representedZariskiModule B S hS T F) ≅
      representedZariskiModule B S hS T'
        ((modulePullback B S hS (representedSpaceMap B S hS g)).obj F) :=
  _root_.AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso (associatedBigEtaleSite B)
      g.left ((representedSmallEtaleModuleEquivalence B S hS T).inverse.obj F)
      (isQuasicoherentOnSite_representedSmallEtaleInverse B S hS T F hF) ≪≫
    (_root_.AlgebraicGeometry.SmallEtale.restrictModule (associatedBigEtaleSite B)
        ((BigFppfOver.toScheme B S hS).obj T') T'.left.property).mapIso
      ((representedModulePullbackIso B S hS g hg).app F).symm

end Represented

end AlgebraicGeometry.Space

end
