/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/PicardStackOpenInCoherentStack.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.SiteConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.CoherentStack
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.PicardFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyBaseChange
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.Deformations.DerivedExistenceHypotheses
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleOpenOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModule
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import SchemeTheory.PropertiesOfSchemes.RestrictFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenRestrictionOver
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPullbackRestrictionIdentification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import Mathlib.CategoryTheory.Sites.CoversTop.Over
public import Preliminaries.ModulesOnSites.Sheaf.OverFiniteFree
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.SitesAndSheaves.Localization.RingedSiteLocalization
public import Preliminaries.ModulesOnSites.Sheaf.SliceRestrictionColimits
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.MorphismsOfSchemes.AffineQcohEquivalence.Basic
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCounit
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleCoveringFpqc
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedObjectRestriction
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import SchemeTheory.Descent.Modules.FiniteLocallyFreeDescent.Fpqc
public import Preliminaries.ModulesOnSites.Spaces.FiniteLocallyFreeSiteComparison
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
public import Preliminaries.Stacks.Quasicoherent.Descent.Smallness
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentOnSite
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplex
public import Preliminaries.ModulesOnSites.GrothendieckAbelian
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.Quasicoherence
public import Mathlib.CategoryTheory.Limits.FullSubcategory
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.CategoryTheory.Limits.Shapes.Products
public import Mathlib.Logic.Small.Basic
public import SchemeTheory.TopologiesOnSchemes.Fppf.StandardCoverings
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartDiagramBaseChangeComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullbackComp
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartSchemeModuleSections
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeOfRank
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AffineHomTfae
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSharpBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FinitePresentationChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleGeometricPointCriterion
public import Mathlib.Algebra.Module.Torsion.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleBaseChange
public import Mathlib.RingTheory.LocalRing.Module
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.CohenMacaulay.Source
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPointEquiv
public import SchemeTheory.MorphismsOfSchemes.Flat.FibrewisePoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import SchemeTheory.PropertiesOfSchemes.FinitePresentationFromAffine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import Preliminaries.MoreOnAlgebra.FinitePresentation.Transport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FinitePresentationChartSections
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FlatModuleLocusOpen
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import Preliminaries.SheavesOnSpaces.StalkFiniteType.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ModulePullbackSupportEquality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import Preliminaries.SheavesOfModules.StalkFiniteType.RingCatStalk
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SmoothAtlas
public import Preliminaries.ModulesOnSites.Sheaf.SitePointStalkColimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullback
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.QuasiCoherent.ChartCoversTop
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteLocallyFreeChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelian
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.CompositeChartData
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartEquivalenceClosure
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSheaves
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleLocallyRinged
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.SupportedSectionsSubsheaf
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Stacks.InvertibleCoherent
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall

/-!
# The Picard stack inside the stack of coherent sheaves with proper support

Let `f : X ⟶ B` be a morphism of algebraic spaces over a scheme `S` of a big fppf site which is
flat, of finite presentation and proper.  Stacks 0D03 says that the natural map
`Pic_{X/B} ⟶ Coh_{X/B}` is representable by open immersions.  The source's proof has two parts.

The first is that the map is well defined: a triple `(T, g, L)` of the Picard stack of Section
0372 is sent to the same triple viewed in Situation 08KB, which works because an invertible
`𝒪_{X_T}`-module is finitely presented, is flat over `T` because `X_T ⟶ T` is flat (Stacks
03MO), and has support proper over `T` because `X_T ⟶ T` is proper (Stacks 04WP).

The second is the content: for an object `(T, g, F)` of `Coh_{X/B}` there is an open
`U ⊆ T` such that a morphism `T' ⟶ T` factors through `U` exactly when the pullback `F_{T'}`
is invertible.  The locus is `U = T ∖ f_T(|X_T| ∖ W₁)` with `W₁ ⊆ |X_T|` the set of points at
which `F` is free of rank one in an étale neighbourhood — the locus of Stacks 0CZT with the rank
pinned to one, which performs the source's two reductions at once.

## Main definitions

* `AlgebraicGeometry.Space.picardObjectToCoherent`: **Stacks 0D03, the natural map on
  objects** — the first part of the source's proof.
* `AlgebraicGeometry.Space.fibrewiseLocus`: the shape `T ∖ f_T(|X_T| ∖ W)` of the locus `U` of
  the second part of the source's proof, with the subset `W ⊆ |X_T|` left free.
* `AlgebraicGeometry.Space.fibrewiseEtaleRankOneFreeLocus`: **Stacks 0D03, the locus `U`** of the
  second part of the source's proof — that shape at the *rank-one* étale free locus, which is
  the source's own `U`.
* `AlgebraicGeometry.Space.fibrewiseEtaleFreeLocus`: the same shape at the locus of Stacks 0CZT,
  that is, the first of the source's two reductions only.

## Main results

* `AlgebraicGeometry.Space.picardObjectToCoherent`: **Stacks 0D03, part one.**
* `AlgebraicGeometry.Space.mem_fibrewiseLocus_iff` and
  `AlgebraicGeometry.Space.isOpen_fibrewiseLocus`: the description of `T ∖ f_T(|X_T| ∖ W)` by
  fibres, and its openness for an open `W`, both for an arbitrary subset `W ⊆ |X_T|`.
* `AlgebraicGeometry.Space.isOpen_fibrewiseEtaleRankOneFreeLocus`: **Stacks 0D03, the
  construction of the source's `U` and its openness** — unconditionally, and with no
  decomposition of `X_T` by rank.
* `AlgebraicGeometry.Space.mem_fibrewiseEtaleFreeLocus_iff` and
  `AlgebraicGeometry.Space.isOpen_fibrewiseEtaleFreeLocus`: the same for the locus of
  Stacks 0CZT, the first of the source's two reductions.
* `AlgebraicGeometry.Space.range_pointsMap_relativeMap_subset_etaleRankOneFreeLocus` and
  `AlgebraicGeometry.Space.range_pointsMap_relativeMap_subset_etaleFreeLocus`: **Stacks 0D03,
  the implication (a) ⟹ (b) on points** — unconditional, at the source's `U` and at the locus of
  Stacks 0CZT respectively.
* `AlgebraicGeometry.Space.range_pointsMap_relativeMap_subset_etaleFreeLocus_of_forall_mem`:
  **Stacks 0D03, the implication (b) ⟹ (a) on points** — unconditional, from the base-change
  clause of Stacks 0CZT.
* `Space.range_pointsMap_relativeMap_subset_etaleFreeLocus_of_isInvertibleModule`:
  **Stacks 0D03, the implication (b) ⟹ (a) on points with (b) at the source's own condition**,
  that `F_{T'}` be invertible — unconditional.

## Implementation notes

**The projections of base changes are the unconditional geometric content here.**  The square
defining `X_T = X ×_Y T` is cartesian with `f` opposite the projection `X_T ⟶ T`
(`AlgebraicGeometry.Space.AlgebraicSpaces.isPullback_fiberProduct`), so Stacks 03MO
(`AlgebraicGeometry.Space.isFlat_isStableUnderBaseChange`, carried whole) and Stacks 04WP
(`AlgebraicGeometry.Space.isProper_isStableUnderBaseChange`, carried whole) apply to it
directly.  Properness of the projection gives both the locally-finite-type hypothesis which
Stacks 0CZD asks for and the closedness on points which makes the locus `U` open.

**All three conditions of Situation 08KB are proved for an invertible module.**
`DCAG.SheafOfModules.isFinitePresentationOnSite_of_isInvertible` supplies finite presentation,
and quasi-coherence follows from
`SheafOfModules.isQuasicoherentOnSite_of_isFinitePresentationOnSite`.  Flatness over the base is
`AlgebraicGeometry.Space.isFlatOver_of_isInvertibleModule`: flatness over the base is read at
geometric points, and there it factors through the source itself, the geometric stalk of an
invertible module being free of rank one by
`AlgebraicGeometry.Space.nonempty_linearEquiv_geometricModuleStalk_of_isInvertibleModule`.
Properness of the support is
`AlgebraicGeometry.Space.isProperOver_supportOfSheaf_of_isInvertibleModule`: the support is
closed by Stacks 07TZ and *any* closed subset is proper over the base along a proper morphism, by
`AlgebraicGeometry.Space.isProperOver_of_isProper` of
`FlatnessOnAlgebraicSpaces/Spaces/Deformations/DerivedExistenceHypotheses.lean`.  Each is
applied to the projection `X_T ⟶ T`, which Stacks 03MO and Stacks 04WP make flat, respectively
proper, so the base-change citations the source makes are performed too.

**The base-change clause of Stacks 0CZT is proved, and both implications below are therefore
unconditional.**  The clause is
`AlgebraicGeometry.Space.etaleFreeLocus_modulePullback_eq` of
`StacksFrontier/AlgebraicGeometry/Spaces/EtaleFreeLocusBaseChange.lean`, registered on Stacks 0CZT
with a which-part note; together with
`AlgebraicGeometry.Space.isOpen_etaleFreeLocus` of
`StacksFrontier/AlgebraicGeometry/Spaces/EtaleFreeLocus.lean`, attributed to openness, the two
cover the whole tag.  The two implications below bind no hypothesis standing in for the
clause.

Of the two inclusions making up the base-change equality, the one needed for the step of
(a) ⟹ (b) that is proved here is not needed at all: a point of `|X_{T'}|` maps to a point of
`|X_T|` lying over a point of `U`, and membership of that image point in the locus is what
`AlgebraicGeometry.Space.mem_fibrewiseLocus_iff` already says.  The implication (b) ⟹ (a) needs
the hard inclusion `W(F_{T'}) ⊆ |X_g|⁻¹(W(F))`, which is the half of the clause that clause (4)
of Stacks 0CZS is for.  The *opposite*, easy inclusion is what the last step of (a) ⟹ (b) needs;
it holds for an arbitrary morphism with no hypothesis
(`AlgebraicGeometry.Space.preimage_etaleRankOneFreeLocus_subset` at rank one and
`AlgebraicGeometry.Space.preimage_etaleFreeLocus_subset` at an arbitrary rank).

**What the hard inclusion needs, and what it does not.**  The source transports
clause (1) of Stacks 0CZS, flatness of the geometric fibre stalk, across the base change.  Three
inputs are needed, and all three are available:

* the base-change invariance of clause (1) —
  `AlgebraicGeometry.Space.flat_geometricFibreModuleStalk_modulePullback_iff` of
  `StacksFrontier/AlgebraicGeometry/Spaces/GeometricFibreStalkBaseChange.lean`.  **It does not need
  condition (2) of Stacks 05WY**:
  it follows at the étale local rings from the cartesian input of Stacks 05VW, because dividing
  by the maximal ideal of the base turns that comparison into a base change along a homomorphism
  out of a field, so the fibre local ring upstairs is *faithfully flat* over the one downstairs
  even though the étale local rings themselves are not.  Condition (2) of Stacks 05WY is still
  neither stated nor proved, and Stacks 05WY is still registered on `(1) ⟺ (3)` only; that is
  now a gap in the registration of Stacks 05WY alone;
* clause (1) `⟺` clause (4) of Stacks 0CZS —
  `AlgebraicGeometry.Space.exists_chartOpen_over_iso_free_iff_flat_geometricFibreModuleStalk`
  of `StacksFrontier/AlgebraicGeometry/Spaces/GeometricFibreStalkFreeness.lean`, attributed
  `0CZS "(1) iff (4)"`;
* the comparison of clause (4)'s Zariski reading of freeness with the locus's small-étale
  reading.  At the *image* point this is what the last hop of the assembly performs, through
  `AlgebraicGeometry.Space.chartOpenNeighborhood` and Stacks 03DX (2) for outright freeness; at
  the point of `|X_{T'}|` the comparison is **not used at all**, and that is what made the
  assembly possible.  Instead the geometric stalk is read directly:
  `AlgebraicGeometry.Space.free_geometricModuleStalk_of_isFreeModule` of
  `StacksFrontier/AlgebraicGeometry/Spaces/GeometricModuleStalkFree.lean` makes the geometric stalk
  of a module free on the small étale site free over the étale local ring at an *arbitrary* index
  type, and
  `AlgebraicGeometry.Space.flat_geometricFibreModuleStalk_comp_modulePullback_iff` of
  `StacksFrontier/AlgebraicGeometry/Spaces/GeometricFibreStalkEtaleLocal.lean` moves clause (1) from
  the étale neighbourhood down to `X_{T'}`.  So the refinement of an arbitrary small étale
  neighbourhood of algebraic spaces by a Zariski open of a scheme chart, which the attribute on
  clause (4) records as not claimed, is still unlanded and is not needed here.

## References

* [Stacks Project, Tag 0D03](https://stacks.math.columbia.edu/tag/0D03)
* [Stacks Project, Tag 0372](https://stacks.math.columbia.edu/tag/0372)
* [Stacks Project, Tag 08KB](https://stacks.math.columbia.edu/tag/08KB)
* [Stacks Project, Tag 03MO](https://stacks.math.columbia.edu/tag/03MO)
* [Stacks Project, Tag 04WP](https://stacks.math.columbia.edu/tag/04WP)
* [Stacks Project, Tag 0CZT](https://stacks.math.columbia.edu/tag/0CZT)
* [Stacks Project, Tag 0CZS](https://stacks.math.columbia.edu/tag/0CZS)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 05WY](https://stacks.math.columbia.edu/tag/05WY)
* [Stacks Project, Tag 0D25](https://stacks.math.columbia.edu/tag/0D25)
* [Stacks Project, Tag 0B8Q](https://stacks.math.columbia.edu/tag/0B8Q)
* [Stacks Project, Tag 0B37](https://stacks.math.columbia.edu/tag/0B37)
* [Stacks Project, Tag 0409](https://stacks.math.columbia.edu/tag/0409)
* [Stacks Project, Tag 04KH](https://stacks.math.columbia.edu/tag/04KH)
* [Stacks Project, Tag 04M0](https://stacks.math.columbia.edu/tag/04M0)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03H5](https://stacks.math.columbia.edu/tag/03H5)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Invertible modules are finitely presented -/

/-- **An invertible module on an algebraic space is of finite presentation on its small étale
site.**  This is the first of the three conditions Situation 08KB imposes, and it is the
assertion "an invertible `𝒪_{X_T}`-module `L` is finitely presented" of the first part of the
proof of Stacks 0D03.  It is
`DCAG.SheafOfModules.isFinitePresentationOnSite_of_isInvertible`, Stacks 0B8N (b) read on an
arbitrary site, at the structure sheaf of the algebraic space. -/
theorem isFinitePresentationOnSite_of_isInvertibleModule {Z : AlgebraicSpaces B S hS}
    (L : Modules.{u, u} B S hS Z.1 Z.2) (hL : IsInvertibleModule Z L) :
    L.IsFinitePresentationOnSite :=
  DCAG.SheafOfModules.isFinitePresentationOnSite_of_isInvertible
    (structureRingPresheaf_isSheaf B S hS Z.1 Z.2) L hL

/-! ### The superseded declared hypotheses

The three `Prop`s below stood for inputs that are now theorems, and nothing in this file uses
them any more: the flatness and proper-support halves of the first part of the proof are
`AlgebraicGeometry.Space.isFlatOver_of_isInvertibleModule` and
`AlgebraicGeometry.Space.isProperOver_supportOfSheaf_of_isInvertibleModule`, and the base-change
clause of Stacks 0CZT is `AlgebraicGeometry.Space.etaleFreeLocus_modulePullback_eq`.  They are
kept, with their original statements, only because other code may name them; their notes below
describe the state of the library when they were written. -/

end AlgebraicGeometry.Space

end
