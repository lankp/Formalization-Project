/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Chow/CoherentSheafCycle.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Divisors.MorphismWeaklyAssociated.SpaceEtalePullback
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.InverseImageDeltaDimension
public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Int.ConditionallyCompleteOrder
public import Mathlib.Order.WithBotTop
public import SchemeTheory.Descent.Germ.TranscendenceDegreeFinite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeDimensionAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Specializations
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsTopology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.TranscendenceDegreeChart
public import Preliminaries.Topology.Dimension.Catenary
public import Preliminaries.Topology.Dimension.DimensionFunctionCatenary
public import Preliminaries.Topology.Dimension.DimensionFunctionObstruction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import Preliminaries.Topology.Dimension.DimensionFunction
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.Decent.IntegralClosedSubspaces
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReasonableImpliesFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.VeryReasonableImpliesReasonable
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ZariskiLocallyQuasiSeparatedVeryReasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.Scheme
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import Preliminaries.Topology.Dimension.CatenaryAdditive
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.Topology.Noetherian.CatenaryOpenCovering
public import Preliminaries.SetTheory.FiniteType
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PropertyGammaPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleCharts
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresSchemes
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactPointsFiniteFibres
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.RelativeDimensionFunction
public import Preliminaries.Topology.Dimension.DimensionFunctionDifference
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpectralPoints
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyClosed
public import Mathlib.Algebra.Category.FGModuleCat.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.Topology.Constructible
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.Over
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeOpenness
public import SchemeTheory.MoreOnMorphisms.Morphisms.FibreDimension.DegreeStratification
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.AffineTarget
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFiniteUniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineAtlas
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.MonomorphismPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactPointsConditions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasiSeparatedFibreProducts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalkGerm
public import Preliminaries.CommutativeAlgebra.Length.SemilinearTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.KrullDimension.Regular
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Divisors.IdealSheafSections
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import SchemeTheory.Schemes.Glueing.ProjectiveLineFiniteType
public import SchemeTheory.Schemes.Glueing.ProjectiveLineSeparated
public import SchemeTheory.Schemes.Glueing.ProjectiveLineUniversallyClosed
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import Mathlib.Algebra.MvPolynomial.Equiv
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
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
public import Mathlib.Order.CompletePartialOrder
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
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.LocallyFreeRank
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Algebra.Homology.HomologySequence
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.Topology.Spectral.Prespectral
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.LocalEquation
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import SchemeTheory.LimitsOfSchemes.ModuleDescent.InvertibleInput
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import SchemeTheory.MorphismsOfSchemes.Support.FiniteType
public import Mathlib.LinearAlgebra.TensorProduct.Tower
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import Preliminaries.CohomologyOfSheaves.Category.ModuleCat.Sheaf.IdealTorsionFree
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Varieties.FiberRank.GenericPoint
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import Preliminaries.Topology.Sober.Generization
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeNonAffine
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleChartSchemePoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPointEquiv
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.FlatModuleLocusOpen
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionAnnihilatedModuleSupport
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.ClosedImmersionGeometricLength
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionModulePushforward
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceQuotientQuasicoherent
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraDegreeZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupportSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ShortExactQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportGeometricStalkCriterion
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedInjective

/-!
# The cycle associated to a coherent sheaf

In Situation 0EDT let `X/B` be good and let `F` be a coherent `𝒪_X`-module. **Stacks 0EEB**
defines two things.

Part (1): for an integral closed subspace `Z ⊆ X` with generic point `ξ` such that `|Z|` is an
irreducible component of `Supp(F)`, the *multiplicity of `Z` in `F`* is the length of `F` at `ξ`
in the sense of Stacks 0EE2; by Stacks 0EE4 it is a positive integer.

Part (2): if `dim_δ(Supp(F)) ≤ k` then the *`k`-cycle associated to `F`* is

`[F]_k = ∑ m_{Z, F} [Z]`,

the sum running over the integral closed subspaces `Z ⊆ X` whose point set is an irreducible
component of `Supp(F)` of δ-dimension `k`. That this really is a `k`-cycle — that the collection
of those point sets is locally finite — is Stacks 0EE5.

A cycle is a coefficient family on the integral closed subspaces of `X`
(`AlgebraicGeometry.Space.cyclesOfDimension` of Stacks 0EDZ), so the formal sum above *is* a
coefficient family and nothing has to be summed. The coefficient family is the one already in the
library, `AlgebraicGeometry.Space.cycleCoeffOfModule`: it assigns to `Z` the length of `F` at the
generic point of `Z` when `Z` has δ-dimension `k`, and `0` otherwise. Those two readings agree
because off `Supp(F)` the length already vanishes, and the content of this file is that the
resulting family lies in `Z_k(X)`.

**Stacks 0EEC** reads that coefficient family back off `[F]_k`: for *every* integral closed
subspace `Z` of δ-dimension `k`, whether or not `|Z|` is a component of `Supp(F)`, the coefficient
of `Z` in `[F]_k` is the length of `F` at the generic point of `Z`.

**Stacks 0EEE** is additivity: for a short exact sequence `0 → F → G → H → 0` of coherent
`𝒪_X`-modules whose three supports have δ-dimension at most `k`, `[G]_k = [F]_k + [H]_k`. Read
coefficientwise through Stacks 0EEC, it is additivity of length in a short exact sequence,
Stacks 00IV, at the generic point of each integral closed subspace of δ-dimension `k`.

## Implementation notes

**The multiplicity is `ℕ∞`-valued.** Length on an algebraic space is
`AlgebraicGeometry.Space.geometricLength`, which takes values in `ℕ∞`, and the multiplicity is
defined at every integral closed subspace, where the length can be infinite. At a generic point of
an irreducible component of the support of a coherent module it is finite and positive, by Stacks
0EE4, `AlgebraicGeometry.Space.geometricLength_ne_top_and_pos_of_isGenericPoint_supportOfSheaf`.
Cycle coefficients are integers, so `AlgebraicGeometry.Space.cycleCoeffOfModule` applies
`ENat.toNat` to it, exactly as the scheme-side `DCAG.Chow.sheafMultiplicity` of Stacks 02QX does.

**The choice of geometric point.** Length is taken at a *geometric* point. Both definitions below
carry a function `γ` assigning a geometric point to each point of `|X|`, together with the
assumption that `γ x` lies over `x`, in the same shape as
`AlgebraicGeometry.Space.cycleCoeffOfModule` and the library's forms of Stacks 0EE2, 0EE3 and 0EED.
Such a `γ` exists, by `AlgebraicGeometry.Space.exists_geometricRepresentative`, and by Stacks 0EE1,
`AlgebraicGeometry.Space.geometricLength_eq_of_image_eq`, the length does not depend on which
geometric point above a point of `|X|` is chosen.

**Local finiteness is proved, not assumed.** The ingredients are those of the source: the support
of a coherent module is closed, by
`AlgebraicGeometry.Space.isClosed_supportOfSheaf_of_isCoherentOnSite`; the point space of `X` is
locally Noetherian, the structure morphism of a good space being locally of finite type over the
locally Noetherian base of Situation 0EDT, so the irreducible components of that closed set are
locally finite by Stacks 0EE5; a subspace with nonzero coefficient has its generic point in the
support — this is where quasi-coherence of `F` enters, through Stacks 07TZ — and attains the
δ-dimension bound, so by Stacks 0EE6 its point set is one of those components; and an integral
closed subspace is determined by its point set, by Stacks 0ENF. The family of point sets of the
subspaces with nonzero coefficient therefore injects into a locally finite family.

**The geometric stalks of a short exact sequence.** Injectivity of the first map and exactness in
the middle come from the left exactness of the sections of a short exact sequence of sheaves of
modules, `SheafOfModules.injective_f_val_app_of_shortExact` and
`SheafOfModules.exact_val_app_of_shortExact`, read on germs. Surjectivity of the second map cannot
be read on sections, where an epimorphism of sheaves is only locally surjective; it goes instead
through `DCAG.SheafOfModules.EpiMono.isLocallySurjective_of_epi` together with the lifting of a
point of the site through a covering sieve, which is part of the datum of such a point. Linearity
of the induced map over the étale local ring is `DCAG.moduleStalkLargeAddMap_smul`, which holds
because a scalar and a stalk element are germs of sections over one common neighbourhood.

**Additivity of the cycle uses the finiteness of Stacks 0EE4.** Additivity of the multiplicity,
`AlgebraicGeometry.Space.moduleMultiplicity_add_of_shortExact`, holds for any short exact sequence.
Cycle coefficients, however, are integers reached from the `ℕ∞`-valued multiplicity by
`ENat.toNat`, which is additive only on finite values. At an integral closed subspace of
δ-dimension `k` whose generic point lies off the support of the middle term the multiplicity is
zero, hence finite, by `AlgebraicGeometry.Space.moduleMultiplicity_ne_top_of_notMem_moduleSupport`.
At one whose generic point lies in that support, the δ-dimension bound makes the generic point a
generic point of an irreducible component of the support, by Stacks 0EE6, and there the length is
finite by Stacks 0EE4. Finiteness for the two outer terms then follows from additivity.

## References

* [Stacks Project, Tag 0EEB](https://stacks.math.columbia.edu/tag/0EEB)
* [Stacks Project, Tag 0EEC](https://stacks.math.columbia.edu/tag/0EEC)
* [Stacks Project, Tag 0EEE](https://stacks.math.columbia.edu/tag/0EEE)
* [Stacks Project, Tag 00IV](https://stacks.math.columbia.edu/tag/00IV)
* [Stacks Project, Tag 0EDT](https://stacks.math.columbia.edu/tag/0EDT)
* [Stacks Project, Tag 0EDZ](https://stacks.math.columbia.edu/tag/0EDZ)
* [Stacks Project, Tag 0EE1](https://stacks.math.columbia.edu/tag/0EE1)
* [Stacks Project, Tag 0EE2](https://stacks.math.columbia.edu/tag/0EE2)
* [Stacks Project, Tag 0EE4](https://stacks.math.columbia.edu/tag/0EE4)
* [Stacks Project, Tag 0EE5](https://stacks.math.columbia.edu/tag/0EE5)
* [Stacks Project, Tag 0EE6](https://stacks.math.columbia.edu/tag/0EE6)
* [Stacks Project, Tag 0ENF](https://stacks.math.columbia.edu/tag/0ENF)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

universe m v w t

namespace DCAG

section ModuleStalkLinearity

variable {C : Type t} [Category.{v} C] [LocallySmall.{w} C]
    {J : GrothendieckTopology C}
    [J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
    (p : J.Point.{w}) (O : Sheaf J CommRingCat.{w})

/-- The map of stalks at a point of a site induced by a morphism of sheaves of modules is linear
over the stalk of the sheaf of rings: a scalar and a stalk element are germs of sections over one
common neighbourhood of the point, where linearity is linearity on sections. -/
theorem moduleStalkLargeAddMap_smul {F₁ F₂ : SheafOfModules.{m} (commRingSheafToRingSheaf O)}
    (α : F₁ ⟶ F₂) (r : (p.presheafFiber (A := CommRingCat.{w})).obj O.obj)
    (z : moduleStalkLarge.{m} p O F₁) :
    moduleStalkLargeAddMap p O α (r • z) = r • moduleStalkLargeAddMap p O α z := by
  refine semilinear_of_semilinear_moduleStalkLargeGerm p O F₁
    (RingHom.id _) (moduleStalkLargeAddMap p O α) ?_ r z
  intro U y a s
  rw [← moduleStalkLargeGerm_smul, moduleStalkLargeAddMap_germ, map_smul,
    moduleStalkLargeGerm_smul, moduleStalkLargeAddMap_germ, RingHom.id_apply]

end ModuleStalkLinearity

end DCAG

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

/-! ### The geometric stalks of a short exact sequence -/

section StalkSequence

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS) (x : GeometricPoint B S hS X.1)

/-- The induced map of geometric stalks, read on a stalk element written through the extension of
scalars which defines the geometric stalk. -/
theorem geometricModuleStalkMap_addEquiv {F G : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ G)
    (w : DCAG.moduleStalkLarge (etaleSitePoint B S hS X.1 x X.2)
      (smallEtaleRingedTopos B S hS X).O F) :
    geometricModuleStalkMap B S hS X x φ (geometricModuleStalkAddEquiv B S hS X x F w) =
      geometricModuleStalkAddEquiv B S hS X x G
        (DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
          (smallEtaleRingedTopos B S hS X).O φ w) :=
  congrArg (fun z => geometricModuleStalkAddEquiv B S hS X x G
      (DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
        (smallEtaleRingedTopos B S hS X).O φ z))
    ((geometricModuleStalkAddEquiv B S hS X x F).symm_apply_apply w)

/-- The induced map of geometric stalks is linear over the étale local ring: it is the map of
stalks of Stacks 05VQ, which is linear over the stalk of the structure sheaf, read through the
extension of scalars along the comparison of that stalk with the étale local ring. -/
theorem geometricModuleStalkMap_smul {F G : Modules.{u, u} B S hS X.1 X.2} (φ : F ⟶ G)
    (r : etaleLocalRing B S hS X.1 x) (z : geometricModuleStalk B S hS X x F) :
    geometricModuleStalkMap B S hS X x φ (r • z) =
      r • geometricModuleStalkMap B S hS X x φ z := by
  obtain ⟨w, rfl⟩ := (geometricModuleStalkAddEquiv B S hS X x F).surjective z
  obtain ⟨c, rfl⟩ := (pointStalkRingEquiv B S hS X x).surjective r
  calc geometricModuleStalkMap B S hS X x φ
        (pointStalkRingEquiv B S hS X x c • geometricModuleStalkAddEquiv B S hS X x F w)
      = geometricModuleStalkMap B S hS X x φ
          (geometricModuleStalkAddEquiv B S hS X x F (c • w)) :=
        congrArg (geometricModuleStalkMap B S hS X x φ)
          (geometricModuleStalkAddEquiv_smul B S hS X x F c w).symm
    _ = geometricModuleStalkAddEquiv B S hS X x G
          (DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O φ (c • w)) :=
        geometricModuleStalkMap_addEquiv B S hS X x φ (c • w)
    _ = geometricModuleStalkAddEquiv B S hS X x G
          (c • DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O φ w) :=
        congrArg (geometricModuleStalkAddEquiv B S hS X x G)
          (DCAG.moduleStalkLargeAddMap_smul (etaleSitePoint B S hS X.1 x X.2)
            (smallEtaleRingedTopos B S hS X).O φ c w)
    _ = pointStalkRingEquiv B S hS X x c •
          geometricModuleStalkAddEquiv B S hS X x G
            (DCAG.moduleStalkLargeAddMap (etaleSitePoint B S hS X.1 x X.2)
              (smallEtaleRingedTopos B S hS X).O φ w) :=
        geometricModuleStalkAddEquiv_smul B S hS X x G c _
    _ = pointStalkRingEquiv B S hS X x c •
          geometricModuleStalkMap B S hS X x φ (geometricModuleStalkAddEquiv B S hS X x F w) :=
        congrArg (fun y => pointStalkRingEquiv B S hS X x c • y)
          (geometricModuleStalkMap_addEquiv B S hS X x φ w).symm

/-- The `𝒪_X`-modules with sections in the universe of the schemes form a balanced category: they
are abelian, the ambient site admitting sheafification in that universe and its local
equivalences being the local bijections. -/
theorem balanced_modules : Balanced (Modules.{u, u} B S hS X.1 X.2) := by
  let : Abelian (Modules.{u, u} B S hS X.1 X.2) :=
    @SheafOfModules.instAbelian _ _ _ _ (smallEtaleRingedSite_hasSheafify B S hS X.1 X.2)
      (smallEtaleRingedSite_wEqualsLocallyBijective B S hS X.1 X.2)
  exact DCAG.SheafOfModules.ImageSubsheaf.balanced_of_abelian

/-- The left-hand map of a short exact sequence of `𝒪_X`-modules is injective on geometric
stalks: a germ it kills dies on a smaller neighbourhood, where the map is injective on
sections. -/
theorem injective_geometricModuleStalkMap_f_of_shortExact
    (σ : ShortComplex (Modules.{u, u} B S hS X.1 X.2)) (hσ : σ.ShortExact) :
    Function.Injective (geometricModuleStalkMap B S hS X x σ.f) := by
  have := balanced_modules B S hS X
  rw [injective_iff_map_eq_zero]
  intro z hz
  obtain ⟨N, s, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x σ.X₁ z
  rw [geometricModuleStalkMap_germ] at hz
  obtain ⟨M, g, hg⟩ := (geometricModuleStalkGerm_eq_zero_iff B S hS X x σ.X₂ N _).mp hz
  refine (geometricModuleStalkGerm_eq_zero_iff B S hS X x σ.X₁ N s).mpr ⟨M, g, ?_⟩
  refine SheafOfModules.injective_f_val_app_of_shortExact hσ (Opposite.op M.chart) ?_
  refine Eq.trans ((PresheafOfModules.naturality_apply σ.f.val g.hom.op s).trans hg) ?_
  exact (map_zero (ConcreteCategory.hom (σ.f.val.app (Opposite.op M.chart)))).symm

/-- An epimorphism of `𝒪_X`-modules is surjective on geometric stalks: an epimorphism of sheaves
of modules is locally surjective, and a covering sieve of a neighbourhood of a geometric point
contains an arrow through which the point lifts. -/
theorem surjective_geometricModuleStalkMap_of_epi {F G : Modules.{u, u} B S hS X.1 X.2}
    (φ : F ⟶ G) [Epi φ] :
    Function.Surjective (geometricModuleStalkMap B S hS X x φ) := by
  intro z
  obtain ⟨N, t, rfl⟩ := geometricModuleStalkGerm_jointly_surjective B S hS X x G z
  have hmem : Presheaf.imageSieve ((PresheafOfModules.toPresheaf
        ((DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS X.1 X.2).O)).obj).map φ.val) t ∈
      SmallEtale.topology B S hS X.1 N.chart :=
    DCAG.SheafOfModules.EpiMono.imageSieve_mem_of_epi φ t
  obtain ⟨V, g, ⟨s, hs⟩, y, hy⟩ := (etaleSitePoint B S hS X.1 x X.2).jointly_surjective _ hmem
    ⟨N.point, N.point_comp⟩
  refine ⟨geometricModuleStalkGerm B S hS X x F ⟨V, y.1, y.2⟩ s, ?_⟩
  refine Eq.trans (geometricModuleStalkMap_germ B S hS X x φ ⟨V, y.1, y.2⟩ s) ?_
  refine Eq.trans (congrArg (geometricModuleStalkGerm B S hS X x G ⟨V, y.1, y.2⟩) hs) ?_
  exact geometricModuleStalkGerm_map B S hS X x G
    (⟨g, congrArg Subtype.val hy⟩ : (⟨V, y.1, y.2⟩ : SmallEtaleNeighborhood x) ⟶ N) t

end StalkSequence

end AlgebraicGeometry.Space

end
