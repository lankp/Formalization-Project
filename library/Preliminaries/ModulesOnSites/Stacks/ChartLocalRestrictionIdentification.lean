/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Stacks/ChartLocalRestrictionIdentification.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedModuleComparison
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Preliminaries.Tags.StacksAttribute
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
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleChartCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartCorrespondenceRingUniverse
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.RestrictionToAlgebraicSpace
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.RingTheory.TensorProduct.Quotient
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Basic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Defs
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import Preliminaries.CommutativeAlgebra.Smooth.Syntomic
public import Preliminaries.CommutativeAlgebra.Syntomic.Morphisms
public import Preliminaries.CommutativeAlgebra.Etale.Lifting
public import Mathlib.RingTheory.Smooth.StandardSmooth
public import Mathlib.RingTheory.Smooth.Basic
public import Mathlib.RingTheory.Extension.Presentation.Core
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
public import SchemeTheory.MoreOnMorphisms.ThickeningMorphism.Stability
public import Preliminaries.SetTheory.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.TopologiesOnSchemes.ExtendingFunctorsSheaf.OpenSubobjects
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentLocality
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# The chart-local identification of restrictions (Stacks 0GQC, Remark 0GQA)

Let `𝒳 ⥤ (Sch/S)_{fppf}` be a category fibred in groupoids representable by an algebraic space
`F`. The proof of Stacks 0GQC rests on the displayed equality
`ℱ|_{U_étale} = (ℱ|_{F_étale})|_{U_étale}` for a scheme `U` étale over `F`, which the source
calls clear and refers to Remark 0GQA for. The two sides live on two different sites of this
library: the left on the small étale site `AlgebraicGeometry.SmallEtale` of the *scheme* `U`,
which local quasi-coherence (Stacks 06WJ) is stated on, and the right on the slice at the chart
of the small étale site `AlgebraicGeometry.Space.SmallEtale` of the algebraic space `F`.

This file builds the *site* half of that identification, unconditionally: the equivalence of
those two sites, continuous and a dense subsite in both directions, together with the equality
of the two structure sheaves across it. With those in hand, Stacks 0GQC is proved from the
module-level half of the identification alone, which is the single hypothesis `hiso` of
`AlgebraicGeometry.Space.isQuasicoherentOnSite_of_chartLocalModuleIdentification`; that half is
proved in `StacksFrontier/AlgebraicGeometry/Stacks/ChartRestrictionModuleIdentification.lean`.

## Main results

* `AlgebraicGeometry.Space.isDenseSubsite_inverse_of_isContinuous`: an equivalence of categories
  continuous in both directions is a dense subsite inclusion in both directions.

## Implementation notes

The equivalence of sites is the composite of
`AlgebraicGeometry.Space.representedSmallEtaleEquivalence` — the small étale site of the
algebraic space represented by a scheme is the small étale site of that scheme — with
`AlgebraicGeometry.Space.SmallEtale.chartLocalizationEquivalence`, Stacks 04M0. Both halves
carry their topology comparison, and both halves identify the two structure sheaves on the
nose: `AlgebraicGeometry.Space.reindexRing_chartLocalizationEquivalence` for the second, and for
the first the fact that `AlgebraicGeometry.Space.representedStructureMapInverse` is the identity.
The composite comparison is therefore again an equality, by `rfl`.

A transport intervenes. The functor `u_F : F_étale ⥤ 𝒳` of Stacks 073M lies over the base only
*propositionally*, `AlgebraicGeometry.Space.restrictionFunctor_comp` being proved from the
equality field of the chosen equivalence over the site; so the scheme below `u_F W` is only
propositionally the scheme underlying the chart `W`, while the composite equivalence above is
typed at the latter. `AlgebraicGeometry.Space.transportSmallEtale` moves the equivalence across
that equality, and each property of it is moved across by its own lemma, proved by substituting
the equality — the transport along an equality of schemes is the identity site, so nothing is
lost and the `rfl` comparisons survive.

The big étale site is taken to be `AlgebraicGeometry.associatedBigEtaleSite` of the big fppf
site, whose size cutoff is that of the big fppf site by `rfl`. That is the canonical choice of
the auxiliary étale site which local quasi-coherence needs and which the source does not make.

## The module-level half

The source's displayed equality has a second half which this file assumes rather than proves,
and it is not a formality; it is proved by `AlgebraicGeometry.Space.chartRestriction_iso`.
Restriction to the small étale site of the scheme below an object
`x` of `𝒳` — Stacks 06W1, `AlgebraicGeometry.Stack.restrictToSmallEtale`, which local
quasi-coherence is stated with — evaluates the module at
`(CategoryTheory.Over.post (p ⋙ CategoryTheory.Over.forget _)).inv.obj …`, a chosen
quasi-inverse of the localization equivalence of Stacks 06W0. Restriction along `u_F` —
equation 075K, `AlgebraicGeometry.Space.etaleRestrictedModuleInverseImage` — evaluates it at
`(AlgebraicGeometry.Space.restrictionFunctor …).obj …`, built from the chosen inverse of the
equivalence over the site. Those two objects of `𝒳` are isomorphic, by uniqueness of lifts in a
category fibred in groupoids, but they are *not* definitionally equal, and the comparison also
has to be shown semilinear for the two structure-sheaf identifications
`AlgebraicGeometry.Stack.localStructurePresheafIso` and
`AlgebraicGeometry.Space.etaleChartStructureHom`, which are built along the two different
routes. That is the content of Remark 0GQA at the module level.

## References

* [Stacks Project, Tag 0GQC](https://stacks.math.columbia.edu/tag/0GQC)
* [Stacks Project, Tag 0GQA](https://stacks.math.columbia.edu/tag/0GQA)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 073M](https://stacks.math.columbia.edu/tag/073M)
* [Stacks Project, Tag 06WJ](https://stacks.math.columbia.edu/tag/06WJ)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite

namespace AlgebraicGeometry.Space

universe u v w u₁ v₁ m

/-! ### An equivalence of sites from continuity in both directions -/

/-- For an equivalence of categories which is continuous in both directions, the inverse is a
dense subsite inclusion. Continuity is cover preservation, cover preservation of each functor is
cocontinuity of the other through the adjunction the equivalence provides, and an equivalence
cocontinuous in both directions is a dense subsite in both directions. -/
theorem isDenseSubsite_inverse_of_isContinuous {C : Type u₁} [Category.{v₁} C]
    {D : Type u} [Category.{v} D] (J : GrothendieckTopology C) (K : GrothendieckTopology D)
    (eqv : C ≌ D) (hF : eqv.functor.IsContinuous J K) (hG : eqv.inverse.IsContinuous K J) :
    eqv.inverse.IsDenseSubsite K J :=
  let hFcov : CoverPreserving J K eqv.functor :=
    (Functor.isContinuous_iff_coverPreserving (F := eqv.functor) (J := J) (K := K)).1 hF
  let hGcov : CoverPreserving K J eqv.inverse :=
    (Functor.isContinuous_iff_coverPreserving (F := eqv.inverse) (J := K) (K := J)).1 hG
  let _h1 : eqv.functor.IsCocontinuous J K :=
    (eqv.toAdjunction.isCocontinuous_iff_coverPreserving J K).2 hGcov
  let _h2 : eqv.inverse.IsCocontinuous K J :=
    (eqv.symm.toAdjunction.isCocontinuous_iff_coverPreserving K J).2 hFcov
  Equivalence.isDenseSubsite_inverse_of_isCocontinuous J K eqv

/-! ### The chart-local data of Stacks 06WJ

The restriction of Stacks 06WJ at the object of `𝒳` attached to an étale chart, the locality of
quasi-coherence over the family of all charts, and the transport of quasi-coherence along an
equality of coefficient sheaves. These are the ingredients of the chart-by-chart proof of
Stacks 0GQC, and they are independent of the identification of sites built below. -/

end AlgebraicGeometry.Space

end
