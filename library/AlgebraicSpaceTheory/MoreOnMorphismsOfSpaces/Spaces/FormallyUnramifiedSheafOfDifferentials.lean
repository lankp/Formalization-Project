/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FormallyUnramifiedSheafOfDifferentials.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Unramified.Differentials
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import SchemeTheory.TopologiesOnSchemes.Fppf
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.RingTheory.Kaehler.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.CategoryTheory.MorphismProperty.Representable
public import SchemeTheory.MorphismsOfSchemes.Limits.DescendingMorphisms.EtaleUnramified
public import SchemeTheory.MorphismsOfSchemes.Unramified.Properties
public import Preliminaries.SetTheory.Cutoff
public import Preliminaries.SetTheory.Monomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import Mathlib.CategoryTheory.Limits.Shapes.Diagonal
public import Mathlib.CategoryTheory.MorphismProperty.Local
public import Mathlib.CategoryTheory.ObjectProperty.SiteLocal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.RelativeProperties
public import Preliminaries.Categories.Pullback
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Sites.Subcanonical
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Representable
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentableAtlasTest
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteProperties
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.Ideal.IdempotentFG
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Mathlib.AlgebraicGeometry.GammaSpecAdjunction
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.RingTheory.RingHom.Smooth
public import Mathlib.AlgebraicGeometry.Restrict
public import SchemeTheory.MorphismsOfSchemes.Differentials.EtaleDescent
public import SchemeTheory.MorphismsOfSchemes.Etale.Basic
public import SchemeTheory.MorphismsOfSchemes.Unramified.Defs
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Abel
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
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Sites.Etale
public import Mathlib.AlgebraicGeometry.Sites.MorphismProperty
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
public import SchemeTheory.TopologiesOnSchemes.ExtendingFunctorsSheaf.OpenSubobjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartBridge
public import AlgebraicSpaceTheory.Bootstrap.Spaces.EtaleSheafSpaceCoverCriterion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleInverseImageStructureSheaf
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingForget
public import Preliminaries.ModulesOnSites.Sheaf.ToposRingImageComposition
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.Simplicial.ComponentRingedTopos.CommRingPullback
public import Preliminaries.ModulesOnSites.Localization.InverseImageComparison
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.RingedToposComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import Preliminaries.ModulesOnSites.Sheaf.ToposCommRingImageAdjunction
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleRestriction
public import Preliminaries.ModulesOnSites.Differentials
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Yoneda
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Mathlib.Algebra.Category.ModuleCat.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Differentials.Presheaf
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PushforwardContinuous
public import Mathlib.CategoryTheory.Sites.Over
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsRepresented
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentialsSchemeComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.WeaklyAssociatedPushforward
import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
import Preliminaries.ModulesOnSites.Sheaf.RingedToposTwoMorphism
import Preliminaries.ModulesOnSites.LocallyRingedSites.IsLocallyRingedCriterion
import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedToposHom
import SchemeTheory.MorphismsOfSchemes.Differentials.Relative
import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.RingedSpaceDifferentials
import Preliminaries.SheavesOfModules.Differentials
import SchemeTheory.Descent.AssociatedModule.SmallEtaleAssociatedSections
import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedObjectRestriction
import SchemeTheory.Descent.QuasiCoherent.PullbackSections
import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import SchemeTheory.MorphismsOfSchemes.Affine.Over
import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
import Preliminaries.ModulesOnSites.Sheaf.DifferentialsPresheafFunctorial
import SchemeTheory.MorphismsOfSchemes.Differentials.DifferentialMap
import Mathlib.Algebra.Homology.ShortComplex.Exact
import Preliminaries.SheavesOfModules.Differentials.Functoriality
import SchemeTheory.MorphismsOfSchemes.RelativeDifferentialStalkMap.Scheme
import Preliminaries.CommutativeAlgebra.Kaehler.JacobiZariski
import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
import Preliminaries.SheavesOnSpaces.Sheafify.ModuleStalkTensor
import SchemeTheory.MorphismsOfSchemes.Differentials.FormallyUnramified
import Mathlib.Algebra.Module.LocalizedModule.Away
import SchemeTheory.MoreOnMorphisms.Smooth.LiftTorsor
import Mathlib.RingTheory.LocalProperties.FinitePresentation
import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
import SchemeTheory.MoreOnMorphisms.Smooth.CotangentQuasicoherent
import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentSheafQuasicoherent
import SchemeTheory.PropertiesOfSchemes.QuasicoherentBasicOpen.Basic
import Preliminaries.CommutativeAlgebra.CechAcyclicity
import SchemeTheory.TopologiesOnSchemes.ZariskiQuasicoherentSheaf
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import SchemeTheory.MorphismsOfSchemes.AffineDifferentialsIso.Surjective
import SchemeTheory.CohomologyOfSchemes.Coherent.IdealSheafFiniteTypeBridge
import SchemeTheory.MorphismsOfSchemes.Differentials.CotangentSheafComparison
import SchemeTheory.Descent.AssociatedModule.SmallEtaleAffineImageCover
import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.RingTheory.Ideal.Cotangent
import SchemeTheory.Schemes.FactorizationCriterion
import SchemeTheory.Divisors.Immersion
import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
import Preliminaries.ModulesOnSites.ToposThickening.Trivialization.AdjunctionForget
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartSchemeModuleComparison
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp

/-!
# Formal unramifiedness of a morphism of algebraic spaces and the vanishing of `Ω_{X/Y}`

Let `S` be a scheme and let `f : X ⟶ Y` be a morphism of algebraic spaces over `S`. Stacks
04G9 asserts that `f` is formally unramified exactly when its sheaf of differentials
`Ω_{X/Y}` of Stacks 04CT is a zero object.

The source's proof combines three statements. Stacks 04G8 reduces formal unramifiedness of `f`
to formal unramifiedness of the scheme morphism `ψ : U ⟶ V` in one commuting square of étale
scheme charts whose two chart maps are surjective; Stacks 02H9 rewrites that as the vanishing
of the sheaf of relative differentials of `ψ`; and Stacks 04CU identifies the restriction of
`Ω_{X/Y}` to the small étale site of `U` with `Ω_{U/V}`, which turns the vanishing of the
latter into the vanishing of the restriction of `Ω_{X/Y}` to a surjective étale chart, and so
into the vanishing of `Ω_{X/Y}` itself.

All four steps are available here and are used:

* Stacks 04G8 is `AlgebraicGeometry.Space.formallyUnramified_iff_surjectiveEtaleChart`;
* Stacks 02H9 is
  `AlgebraicGeometry.Scheme.Hom.formallyUnramified_iff_isZero_relativeDifferentials`;
* the last step — a sheaf of modules on `X` vanishes as soon as its restriction to a
  surjective étale chart does — is proved below as
  `AlgebraicGeometry.Space.isZero_of_isZero_modulePullback_chart`, from the faithfulness of
  that restriction, `AlgebraicGeometry.Space.faithful_modulePullback`.
* Stacks 04CU is `AlgebraicGeometry.Space.sheafOfDifferentialsEtaleLocalizationIso`, which
  produces the identification `Ω_{X/Y}|_{U_étale} ≅ Ω_{ψ}` of the restriction with the
  *spaces*-level sheaf of differentials of `ψ`; Stacks 04CS, in the form
  `AlgebraicGeometry.Space.sheafOfDifferentialsRepresentedIso`, identifies the latter with the
  small-étale module associated to the scheme-level `Ω_{U/V}` that Stacks 02H9 speaks about,
  and `AlgebraicGeometry.Space.isZero_representedAssociatedModule_iff` turns the vanishing of
  the associated module back into the vanishing of `Ω_{U/V}`.

Stacks 04CU is available too, and is used, not assumed:
`AlgebraicGeometry.Space.sheafOfDifferentialsEtaleLocalizationIso` produces the identification
`Ω_{X/Y}|_{U_étale} ≅ Ω_{U/V}` on any commuting square of étale charts, unconditionally.  Its
right-hand side is the *spaces*-level sheaf of differentials of `ψ` read as a morphism of
represented algebraic spaces, which Stacks 04CU's final sentence identifies, through
Stacks 04CS, with the scheme-level `Ω_{U/V}` that Stacks 02H9 speaks about.  This development
has the invertibility clause of Stacks 04CS, at zero objects
`AlgebraicGeometry.Space.sheafOfDifferentialsSchemeVanishing`: for every morphism `ψ` of
schemes of the big fppf site, the spaces-level sheaf of differentials of `ψ` vanishes exactly
when the scheme-level sheaf of relative differentials of `ψ` does.  So nothing is carried.  The
chart-square form `AlgebraicGeometry.Space.SheafOfDifferentialsChartComparison` in which both
directions of the equivalence use that comparison is *derived* from it below, by Stacks 04CU.

**Its `mpr` half is no longer a hypothesis.**
`StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsSchemeVanishing.lean` proves the
vanishing shadow of Stacks 04CS in the direction that needs no surjectivity of the comparison
map, and hence proves the `mpr` half of the chart comparison outright as
`AlgebraicGeometry.Space.sheafOfDifferentialsChartComparison_mpr`.  That is the only half the
forward implication of Stacks 04G9 consumes, so the forward implication is available with no
hypothesis at all, as
`AlgebraicGeometry.Space.isZero_sheafOfDifferentials_of_formallyUnramified` in that module.
The `mp` half, which the converse implication consumes, is still open: the comparison map
`AlgebraicGeometry.SmallEtale.differentialsComparison` lands *in* the small-étale
differentials, so a zero target says nothing about its source without surjectivity.

**So the comparison below is no longer an independent assumption.**  Its open half is isolated as
`AlgebraicGeometry.Space.SheafOfDifferentialsChartComparisonMp`, and
`AlgebraicGeometry.Space.sheafOfDifferentialsChartComparison_of_mp` derives the whole equivalence
from that half; anything that needs the equivalence should assume the half.  No consumer of this
library assumes either any more: the two that assumed the equivalence, in
`StacksFrontier/AlgebraicGeometry/Spaces/ConormalSequenceUnramifiedPair.lean`, spent it only on the
forward implication of Stacks 04G9 and now call that unconditionally.

The comparison of Stacks 04CS that this shadows is itself carried in one canonical statement,
`AlgebraicGeometry.Space.SchemeDifferentialsComparison`
(`MoreOnMorphismsOfSpaces/Spaces/SheafOfDifferentialsSchemeComparison.lean`).  The chart
comparison below is *not* a restatement of it and does not follow from it: an isomorphism
`Ω^{spaces}_ψ ≅ (Ω_{U/V})^a` carries a vanishing of the left side to a vanishing of the right,
and only Stacks 08H8's faithfulness assertion for the associated-module functor of
Stacks 03DU (4) would return from there to `Ω_{U/V}` — and that assertion is in this tree only
for the pullback of the abstract morphism of ringed topoi,
`AlgebraicGeometry.SmallEtale.isZero_of_isZero_toZariskiModulePullback`, which is not that
functor.

## Main results

* `AlgebraicGeometry.Space.isZero_of_isZero_modulePullback_chart`: a sheaf of modules on an
  algebraic space is a zero object as soon as its restriction along a surjective étale scheme
  chart is.

## References

* [Stacks Project, Tag 04G9](https://stacks.math.columbia.edu/tag/04G9)
* [Stacks Project, Tag 04G8](https://stacks.math.columbia.edu/tag/04G8), the reduction of
  formal unramifiedness to a surjective étale chart square.
* [Stacks Project, Tag 02H9](https://stacks.math.columbia.edu/tag/02H9), the equivalence for
  a morphism of schemes.
* [Stacks Project, Tag 04CT](https://stacks.math.columbia.edu/tag/04CT), the sheaf of
  differentials of a morphism of algebraic spaces.
* [Stacks Project, Tag 04CU](https://stacks.math.columbia.edu/tag/04CU), the identification
  `Ω_{X/Y}|_{U_étale} = Ω_{U/V}`.
* [Stacks Project, Tag 04CS](https://stacks.math.columbia.edu/tag/04CS), the comparison of the
  differentials of a morphism of schemes on its small Zariski and small étale sites.
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU), the pullback of
  modules along a morphism of algebraic spaces.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A sheaf of `𝒪_X`-modules on an algebraic space `X` over `S` is a zero object as soon as
its restriction along a surjective étale scheme chart is one.

The restriction along such a chart is faithful by
`AlgebraicGeometry.Space.faithful_modulePullback`. The vanishing of the restriction identifies
any two morphisms out of it, so the restrictions of the identity and of the zero morphism of
the module agree, and faithfulness returns that to the module itself, where a vanishing
identity is the vanishing of the module. -/
theorem isZero_of_isZero_modulePullback_chart {X : AlgebraicSpaces B S hS}
    (U : BigFppfOver B S hS) (i : schemeSpace U ⟶ X) (hi : IsEtale B S hS i.hom)
    (hs : (MorphismProperty.inverseImage (@AlgebraicGeometry.Surjective.{u})
      (BigFppfOver.toScheme B S hS)).presheaf i.hom)
    {M : Modules.{u, u} B S hS X.1 X.2}
    (hM : IsZero ((modulePullback B S hS i).obj M)) : IsZero M := by
  have := faithful_modulePullback B S hS U i hi hs
  exact (IsZero.iff_id_eq_zero M).mpr ((modulePullback B S hS i).map_injective (hM.eq_of_src _ _))

end AlgebraicGeometry.Space

end
