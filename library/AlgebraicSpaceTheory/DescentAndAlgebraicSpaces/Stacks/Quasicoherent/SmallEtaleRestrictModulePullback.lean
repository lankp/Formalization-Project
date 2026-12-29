/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/Quasicoherent/SmallEtaleRestrictModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pullback
public import Preliminaries.Tags.StacksAttribute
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
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.CategoryTheory.Sites.Grothendieck
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import Preliminaries.Stacks.StructureSheaf
public import Mathlib.CategoryTheory.Comma.Over.Pullback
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
public import Preliminaries.Categories.Adjunction.ConjugateNaturality
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Basic
public import Mathlib.CategoryTheory.Sites.CoverLifting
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
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Bicategory.Grothendieck
public import Mathlib.Tactic.CategoryTheory.Slice
public import Mathlib.Algebra.Category.Grp.Basic
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Mathlib.CategoryTheory.Bicategory.Modification.Lax
public import Mathlib.CategoryTheory.PUnit

/-!
# Restriction to the small Zariski site commutes with pullback, on quasi-coherent modules

`AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso` is the identification
`(r^*𝓕)^a ≅ ε_a^*(𝓕^a)` of **Stacks 03LC (1)** for a morphism `a : X ⟶ Y` of a big étale site,
and `AlgebraicGeometry.SmallEtale.associatedModuleObjBaseChangeIso_comp` says that those
identifications compose.  This file reads that square in the opposite direction, along the right
adjoint `𝒢 ↦ 𝒢|_{X_Zar}` of `𝓕 ↦ 𝓕^a`, on the quasi-coherent modules where the two functors are
mutually inverse:

`r^*(𝒢|_{Y_Zar}) ≅ (ε_a^*𝒢)|_{X_Zar}`

for a quasi-coherent `𝒪`-module `𝒢` on the small étale site of `Y`, together with its
composition law.  This is the comparison that transports a descent datum of quasi-coherent
modules on the small étale sites of the schemes of a family to a descent datum of quasi-coherent
`𝒪`-modules on those schemes, where the effectivity of Stacks 023T can consume it.

Nothing here inverts a functor.  The comparison is built out of the unit and the counit of
`AlgebraicGeometry.SmallEtale.associatedModuleAdjunction`, both of which are isomorphisms in the
situation at hand — the unit at a quasi-coherent `𝒪_X`-module by Stacks 0GN7
(`AlgebraicGeometry.SmallEtale.unitIsoOnQuasicoherent`) and the counit at a quasi-coherent module
on the small étale site by `AlgebraicGeometry.SmallEtale.isIso_counit` — so the comparison is a
named composite of named isomorphisms, and the quasi-inverse of Stacks 03DX (2) is never used.

## Main results

* `AlgebraicGeometry.SmallEtale.isQuasicoherentOnSite_pullback`: **the pullback along `ε_a` of a
  quasi-coherent module on the small étale site of `Y` is quasi-coherent on the small étale site
  of `X`.**
* `AlgebraicGeometry.SmallEtale.restrictModulePullbackObjIso`:
  **`r^*(𝒢|_{Y_Zar}) ≅ (ε_a^*𝒢)|_{X_Zar}`**, for `𝒢` quasi-coherent on the site.

## Implementation notes

The composition law is proved by transposing both sides across
`AlgebraicGeometry.SmallEtale.associatedModuleAdjunction` at `X`, where the transpose of the
comparison is the characterisation above: the transposed identity is then the naturality of
`AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso` in the module, the naturality of
`AlgebraicGeometry.SmallEtale.smallEtalePullbackCompIso` in the module, and
`AlgebraicGeometry.SmallEtale.associatedModuleObjBaseChangeIso_comp` itself.  **No associativity
pentagon for `AlgebraicGeometry.SmallEtale.smallEtalePullbackCompIso` is used, and none is
needed**: only two pullbacks are ever contracted at once, and the three-fold contraction that a
cocycle condition reads over a triple fibre product is handled, on the side of the modules on the
schemes, by the pseudofunctor coherence of `AlgebraicGeometry.Scheme.Modules.pseudofunctor`.

No `stacks` attribute is registered.  Stacks 03LC (1) is tagged where
`AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso` is built and Stacks 03DX (2) where
its clauses are proved; what is added here is the reading of the first along the right adjoint of
the second, which is a step in the proof of Stacks 04W8 and not a clause of any of them.

## References

* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 0GN7](https://stacks.math.columbia.edu/tag/0GN7)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 04W8](https://stacks.math.columbia.edu/tag/04W8)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) {X Y Z : B.Scheme} (a : X ⟶ Y) (b : Y ⟶ Z)

/-- **The pullback along `ε_a` of a quasi-coherent module on the small étale site of `Y` is
quasi-coherent on the small étale site of `X`.**

The restriction `𝒢|_{Y_Zar}` is quasi-coherent by
`AlgebraicGeometry.SmallEtale.isQuasicoherent_restrictModule`, its pullback along `r` is
quasi-coherent by Stacks 01BG, hence its associated module is quasi-coherent on the site by
Stacks 03DV (2); and `AlgebraicGeometry.SmallEtale.associatedModuleObjBaseChangeIso` followed by
the pullback of the counit identifies that associated module with `ε_a^*𝒢`. -/
public theorem isQuasicoherentOnSite_pullback
    (N : SheafOfModules.{u} (structureSheaf B Y.obj Y.property))
    (hN : N.IsQuasicoherentOnSite) :
    ((SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).obj
      N).IsQuasicoherentOnSite :=
  have h₁ : SheafOfModules.IsQuasicoherent (R := Y.obj.ringCatSheaf)
      ((restrictModule B Y.obj Y.property).obj N) :=
    isQuasicoherent_restrictModule B Y.obj Y.property N hN
  have _h₂ : IsIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app N) :=
    isIso_counit B Y.obj Y.property N hN h₁
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (associatedModuleObjBaseChangeIso B a ((restrictModule B Y.obj Y.property).obj N) ≪≫
      (SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).mapIso
        (asIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app N)))
    (isQuasicoherentOnSite_associatedModule_of_isQuasicoherent B X.obj X.property _
      (DCAG.Modules.isQuasicoherent_pullback (schemeHom B a) _ h₁))

/-- **Restriction to the small Zariski site commutes with pullback, on a module which is
quasi-coherent on the small étale site.**  For `a : X ⟶ Y` of a big étale site, with `r` the
underlying morphism of schemes and `ε_a` the morphism of ringed sites of Stacks 070R (2), and for
a quasi-coherent `𝒪`-module `𝒢` on the small étale site of `Y`,

`r^*(𝒢|_{Y_Zar}) ≅ (ε_a^*𝒢)|_{X_Zar}`.

It is the unit of `AlgebraicGeometry.SmallEtale.associatedModuleAdjunction` at `r^*(𝒢|_{Y_Zar})`
— an isomorphism, that module being quasi-coherent — followed by the restriction of
`AlgebraicGeometry.SmallEtale.associatedModuleObjBaseChangeIso` and of the pullback of the
counit, which is an isomorphism by `AlgebraicGeometry.SmallEtale.isIso_counit`. -/
public noncomputable def restrictModulePullbackObjIso
    (N : SheafOfModules.{u} (structureSheaf B Y.obj Y.property))
    (hN : N.IsQuasicoherentOnSite) :
    (Scheme.Modules.pullback (schemeHom B a)).obj
        ((restrictModule B Y.obj Y.property).obj N) ≅
      (restrictModule B X.obj X.property).obj
        ((SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).obj N) :=
  have h₁ : SheafOfModules.IsQuasicoherent (R := Y.obj.ringCatSheaf)
      ((restrictModule B Y.obj Y.property).obj N) :=
    isQuasicoherent_restrictModule B Y.obj Y.property N hN
  have _hu : IsIso ((associatedModuleAdjunction B X.obj X.property).unit.app
      ((Scheme.Modules.pullback (schemeHom B a)).obj
        ((restrictModule B Y.obj Y.property).obj N))) :=
    unitIsoOnQuasicoherent B X.obj X.property
      ⟨_, DCAG.Modules.isQuasicoherent_pullback (schemeHom B a) _ h₁⟩
  have _hc : IsIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app N) :=
    isIso_counit B Y.obj Y.property N hN h₁
  asIso ((associatedModuleAdjunction B X.obj X.property).unit.app
      ((Scheme.Modules.pullback (schemeHom B a)).obj
        ((restrictModule B Y.obj Y.property).obj N))) ≪≫
    (restrictModule B X.obj X.property).mapIso
      (associatedModuleObjBaseChangeIso B a ((restrictModule B Y.obj Y.property).obj N) ≪≫
        (SheafOfModules.pullback.{u} (smallEtaleStructureMapRing B a)).mapIso
          (asIso ((associatedModuleAdjunction B Y.obj Y.property).counit.app N)))

end AlgebraicGeometry.SmallEtale

end
