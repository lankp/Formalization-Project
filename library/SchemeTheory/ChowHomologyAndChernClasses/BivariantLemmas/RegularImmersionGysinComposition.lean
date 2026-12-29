/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/BivariantLemmas/RegularImmersionGysinComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicSectionPullback
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPullback
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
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
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.Divisors.AssociatedPoints.Reduced
public import Mathlib.AlgebraicGeometry.Restrict
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.Topology.Sheaves.CommRingCat
public import SchemeTheory.Divisors.AssociatedPoints.AffineComparison
public import SchemeTheory.Divisors.AssociatedPoints.Quasicoherent
public import SchemeTheory.Divisors.Flatness.WeaklyAssociated
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic
public import Mathlib.Topology.Sheaves.Presheaf
public import Mathlib.Topology.Sheaves.Sheafify
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Category.Ring.Limits
public import SchemeTheory.Divisors.Meromorphic.MeromorphicSections
public import Mathlib.RingTheory.Localization.BaseChange
public import SchemeTheory.Divisors.MeromorphicStalk.ModuleStalk
public import Preliminaries.ModulesOnSites.Presheaf.ChangeOfRingsAdjunction
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Preliminaries.ModulesOnSites.Sheaf.ChangeOfRingsSheafification
public import Preliminaries.ModulesOnSites.DifferentialsComparisonMap
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.GenericFibre
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Divisors.IdealSheafSections
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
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
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import SchemeTheory.Divisors.EffectiveCartier
public import SchemeTheory.MoreOnFlatness.StalkIdealSheaf
public import SchemeTheory.Divisors.AssociatedPoints.MinimalSupport
public import SchemeTheory.Divisors.AssociatedPoints.StructureSheafStalk
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.Algebra.GroupWithZero.Action.Regular
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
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
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.Divisors.AssociatedPoints
public import Mathlib.Data.ENat.BigOperators
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Nakayama
public import SchemeTheory.PropertiesOfSchemes.Regular
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.IdealSheafResolution
public import Preliminaries.CommutativeAlgebra.Blowup.Affine
public import Preliminaries.CommutativeAlgebra.Blowup.Basic
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Mathlib.AlgebraicGeometry.Stalk
public import SchemeTheory.Divisors.ReesAlgebra.AffineCharts
public import SchemeTheory.LimitsOfSchemes.KerDetected.RingColimit
public import Mathlib.AlgebraicGeometry.Cover.Open
public import Mathlib.CategoryTheory.ConcreteCategory.EpiMono
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot
public import SchemeTheory.ChowHomologyAndChernClasses.FlatPullbackCycles.SchemeTheoreticImage
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveLineDivisorDegree.Degree
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import SchemeTheory.Divisors.Reflexive.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.IdealSheafComparison
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import SchemeTheory.MoreOnMorphisms.Thickenings
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.Algebra.Module.CharacterModule
public import Mathlib.Algebra.TrivSqZeroExt.Basic
public import Mathlib.RingTheory.Extension.Cotangent.Basic
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.Unramified.Basic
public import Mathlib.Algebra.Module.Torsion.Basic
public import SchemeTheory.MorphismsOfSchemes.Smooth.CotangentExistence
public import SchemeTheory.Schemes.Smooth.TildeTransport
public import Mathlib.AlgebraicGeometry.Gluing
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.SheavesOfModules.LocallyFree
public import SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.AffineIdentification
public import SchemeTheory.Divisors.ConormalAlgebra.ReesPullback
public import SchemeTheory.Divisors.NormalCone.Functoriality.AffineChartMap
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import Preliminaries.CommutativeAlgebra.Filtration.AssociatedGraded
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import SchemeTheory.MorphismsOfSchemes.Conormal.IdealLift
public import SchemeTheory.MorphismsOfSchemes.Conormal.AffineSections
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.Sites
public import SchemeTheory.CohomologyOfSchemes.CoherentKernel.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFree.Sheaf
public import SchemeTheory.Divisors.ReflexiveEquivalence.StalkDescent
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import SchemeTheory.CohomologyOfSchemes.PushforwardCoherent
public import SchemeTheory.MorphismsOfSchemes.AffineAlgebraEquivalence2.Basic
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecBaseChange.BaseChange
public import Preliminaries.SheavesOfModules.Cohomology.GlobalGeneration.Stalks
public import Preliminaries.SheavesOfModules.StalkTensorRing
public import Preliminaries.SheavesOfModules.InternalHomLocalKernel.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFreeDescent.FlatFinitePresentation
public import SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition
public import SchemeTheory.MorphismsOfSchemes.Conormal.ConormalSequenceMiddle
public import Preliminaries.CohomologyOfSheaves.StrictlyPerfect.LocalLiftingOverASlice
public import SchemeTheory.Divisors.Descent.LocalOnTarget.RegularImmersion
public import SchemeTheory.Divisors.Implications
public import SchemeTheory.ConstructionsOfSchemes.Conormal.Charts
public import Preliminaries.SheavesOnSpaces.Basis.ModuleHomOnBasis
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp
public import Preliminaries.SheavesOnSpaces.PullbackPseudofunctor.Basic
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.RingTheory.MvPolynomial.IrreducibleQuadratic
public import Mathlib.RingTheory.MvPowerSeries.Equiv
public import Mathlib.RingTheory.TotallySplit
public import Mathlib.Tactic.ENatToNat
public import Mathlib.Tactic.Polynomial.Basic
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Divisors.Immersion
public import SchemeTheory.Divisors.ConormalLocallyFree
public import SchemeTheory.MorphismsOfSchemes.ClosedImmersionFinitePresentation.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import SchemeTheory.Schemes.FactorizationCriterion
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import SchemeTheory.Divisors.AssociatedPoints.Finiteness
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Generators
public import SchemeTheory.Divisors.Regular
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.MoreOnAlgebra.Descent
public import Preliminaries.MoreOnAlgebra.Ideal
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction

/-!
# Gysin maps of a composite of regular immersions

Let `(S, δ)` be the base situation of chapter 42 of the Stacks Project and let `i : Z ⟶ Y` and
`j : Y ⟶ X` be regular immersions of schemes locally of finite type over `S`. Stacks 0FF0 asserts
two things: that `j ∘ i` is again a regular immersion, and that

  `(j ∘ i)^! = i^! ∘ j^!`.

The first assertion is Stacks 067Q. The second follows from Stacks 0FEC once the three canonical
normal bundles of `i`, `j` and `j ∘ i` are exhibited as a conormal-compatible triple, and that is
what this file constructs: the normal bundle of a regular immersion is the dual of its conormal
sheaf, the conormal sheaf of a regular immersion is finite locally free and therefore reflexive,
and the short exact sequence

  `0 ⟶ i^* 𝒞_{Y/X} ⟶ 𝒞_{Z/X} ⟶ 𝒞_{Z/Y} ⟶ 0`

of Stacks 063N is the sequence of duals that Stacks 0FEC asks for, read through reflexivity.

## Main definitions

* `DCAG.Chow.VirtualNormalBundle.ofIsRegularImmersion` — the normal bundle of a regular
  immersion of locally Noetherian schemes, as a virtual normal bundle in the sense of
  Stacks 0FBQ.
* `DCAG.Chow.ConormalCompatibleVirtualNormalBundles.ofIsRegularImmersion` — the three normal
  bundles of a pair of regular immersions, together with the short exact sequence of their duals
  and its two squares against the conormal sequence of Stacks 062S.

## Main results

* `DCAG.AlgebraicGeometry.isRegularImmersion_comp` — the first assertion of Stacks 0FF0; it is
  Stacks 067Q and is proved in
  `SchemeTheory.Divisors.AlgebraicGeometry.MoreMorphisms.RegularImmersion.Composition`, so this file
  only
  records the tag against it.
* `DCAG.Chow.isIso_toDoubleDual_conormalModule` — the conormal sheaf of a regular
  immersion of locally Noetherian schemes is reflexive.
* `DCAG.Chow.localizedChernClass_cap_eq_bivariantCompositeCap_of_isRegularImmersion` — the
  second assertion of Stacks 0FF0 read on cap products: the Gysin map of `j ∘ i` is cap with
  `j^!` followed by cap with `i^!`.

## Implementation notes

### The normal bundle through reflexivity

`DCAG.Chow.VirtualNormalBundle` asks for a finite locally free module `𝒩` together with a
surjection `𝒩^∨ ⟶ 𝒞`. For a regular immersion the conormal sheaf `𝒞` is itself finite locally
free, by Stacks 063N, and `𝒩 = 𝒞^∨` works: `𝒩^∨ = 𝒞^∨∨` is `𝒞` again, through the canonical map
`DCAG.AlgebraicGeometry.ReflexiveModules.toDoubleDual`, which is an isomorphism for a finite
locally free module on a locally Noetherian scheme. Local Noetherianness of the source enters
only here; in the situation of Stacks 0FF0 it holds because the source is locally of finite type
over the locally Noetherian base.

So the three structural surjections of the triple below are isomorphisms, and the sequence of
duals it carries is the conormal sequence conjugated by them. Short exactness is therefore
exactly the short exactness of the conormal sequence, which for a regular immersion `i` is
Stacks 063N.

`DCAG.Chow.isFiniteLocallyFree_dualSheaf_of_schemeOpens` repeats, for the site of opens of a
scheme, the statement of Stacks 0FA7 that the dual of a finite locally free module is finite
locally free: every point has a neighbourhood trivialising the module on a finite index set, and
the dual of the restriction is the restriction of the dual.

### What the second assertion rests on

The localized Chern class `c(Z ⟶ X, 𝒩)` of Stacks 0FBK is not constructed in this repository and
is a parameter, `DCAG.Chow.LocalizedChernClassRule`; see the implementation notes of
`StacksFrontier.AlgebraicGeometry.Chow.BivariantLemmas.LocalizedChernComposition`. The two results
below consume the two theorems of Stacks 0FEC in the repository's own form, in which the
composition formula for the three parameterized classes is an input. What this file supplies is
the geometric half of Stacks 0FF0: the datum that instantiates Stacks 0FEC at a pair of regular
immersions.

## References

* [Stacks Project, Tag 0FF0](https://stacks.math.columbia.edu/tag/0FF0)
* [Stacks Project, Tag 0FEC](https://stacks.math.columbia.edu/tag/0FEC)
* [Stacks Project, Tag 067Q](https://stacks.math.columbia.edu/tag/067Q)
* [Stacks Project, Tag 063N](https://stacks.math.columbia.edu/tag/063N)
* [Stacks Project, Tag 0FBQ](https://stacks.math.columbia.edu/tag/0FBQ)
* [Stacks Project, Tag 0FBK](https://stacks.math.columbia.edu/tag/0FBK)
* [Stacks Project, Tag 0FA7](https://stacks.math.columbia.edu/tag/0FA7)
* [Stacks Project, Tag 0B75](https://stacks.math.columbia.edu/tag/0B75)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.RegularIdealSheaf
open DCAG.AlgebraicGeometry.ReflexiveModules
open DCAG.SheafOfModules.InternalHom
open DCAG.Immersion DCAG.Thickenings

universe u

namespace DCAG.Chow

/-! ### The dual of a finite locally free module on a scheme -/

/-- The dual `ℰ^∨ = SheafHom(ℰ, 𝒪_X)` of a finite locally free module on a scheme is finite
locally free; the rank of `ℰ` is not assumed constant. Every point has a neighbourhood on which a
local free presentation trivialises `ℰ` on a finite index set, and there `ℰ^∨` is free on the
same index set. -/
theorem isFiniteLocallyFree_dualSheaf_of_schemeOpens {X : Scheme.{u}} (E : X.Modules)
    (hE : _root_.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := X.ringCatSheaf) E) :
    _root_.AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := X.ringCatSheaf) (dualSheaf E) := by
  apply _root_.AlgebraicGeometry.SheafOfModules.isFiniteLocallyFree_of_forall_exists_iso_free_over
  intro x
  obtain ⟨q, hq, hqf⟩ := hE.exists_isFiniteLocallyFreeData
  obtain ⟨idx, hxi⟩ := ((Opens.coversTop_iff _ q.X).1 q.coversTop).exists_mem x
  have hiso : IsIso (q.generators idx).π := hq.isIso idx
  have hfin : Finite (q.generators idx).I := (hqf.isFiniteType idx).finite
  exact ⟨q.X idx, hxi, (q.generators idx).I, hfin,
    ⟨DCAG.AlgebraicGeometry.ReflexiveModules.freeIsoDualSheafOver X (q.X idx) E
      (asIso (q.generators idx).π)⟩⟩

/-! ### The first assertion

It is Stacks 067Q, proved as `DCAG.AlgebraicGeometry.isRegularImmersion_comp`: the composite of
two regular immersions is a regular immersion, with local finite type over the base playing no
role. -/

add_to_stacks 0FF0 "first assertion: the composite of two regular immersions of schemes locally \
of finite type over the base is a regular immersion; local finite type over the base is not \
used, and the assertion is DCAG 067Q" DCAG.AlgebraicGeometry.isRegularImmersion_comp

end DCAG.Chow

end
