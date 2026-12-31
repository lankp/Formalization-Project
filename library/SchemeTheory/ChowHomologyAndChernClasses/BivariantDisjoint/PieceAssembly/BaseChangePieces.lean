/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/BivariantDisjoint/PieceAssembly/BaseChangePieces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ChowHomologyAndChernClasses.Bivariant.Basic
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Descent.EffectiveEpi.QuasicoherentSections
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.RelativeDimension
public import SchemeTheory.MorphismsOfSchemes.SchemeTheoreticImage.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.Separated
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.Equidimensional
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.QuasiFinite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import SchemeTheory.ChowHomologyAndChernClasses.ClopenDecomposition.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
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
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicSectionPullback
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPullback
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.ResidueFieldMap
public import SchemeTheory.Schemes.FibreResidueField
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.ClassRule
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import SchemeTheory.Divisors.Chow.MeromorphicSheafComparison.GenericStalk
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
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.ChowHomologyAndChernClasses.FibreCycles.SectionRange
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.Divisors.Chow.UniversalPrincipalDivisor.InfinityCartier
public import SchemeTheory.Divisors.DivisorFlatPullback.Basic
public import SchemeTheory.Divisors.EffectiveCartierComplement
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
public import Preliminaries.CommutativeAlgebra.Length.RingEquiv
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Length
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
public import SchemeTheory.ChowHomologyAndChernClasses.UniversalPrincipalDivisor
public import SchemeTheory.Schemes.CoherentPushforwardCriteria.ClosureSubscheme
public import SchemeTheory.ChowHomologyAndChernClasses.FibreCycles
public import SchemeTheory.Divisors.AssociatedPoints
public import Mathlib.Data.ENat.BigOperators
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.ProjectiveLineIntegral
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import Mathlib.FieldTheory.RatFunc.AsPolynomial
public import Mathlib.AlgebraicGeometry.Morphisms.Preimmersion
public import SchemeTheory.Schemes.BaseChange.Points
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.MorphismsOfSchemes.Birational.GenericResidueField
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFree.FiniteFlat
public import Mathlib.RingTheory.Polynomial.Ideal
public import SchemeTheory.Divisors.RegularImmersion.FibrePrincipalDictionary
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.Algebra.Category.Ring.Constructions
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.RingTheory.Finiteness.Nakayama
public import Mathlib.RingTheory.Nakayama
public import SchemeTheory.PropertiesOfSchemes.Regular
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.IdealSheafStalk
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
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.ChowHomologyAndChernClasses.FlatPullbackCycles.SchemeTheoreticImage
public import Mathlib.AlgebraicGeometry.Fiber
public import SchemeTheory.ChowHomologyAndChernClasses.FieldSituation.Base
public import SchemeTheory.ChowHomologyAndChernClasses.ProjectiveLineDivisorDegree.Degree
public import SchemeTheory.ChowHomologyAndChernClasses.ProperPushforwardPrincipal.Basic

/-!
# Assembling a bivariant class from classes on the pieces of a disjoint union decomposition

Let `(S, δ)` be the base situation of chapter 42 of the Stacks Project, let `f : X ⟶ Y` be a
morphism of schemes locally of finite type over `S`, let `X = ∐_{i ∈ I} X_i` and
`Y = ∐_{j ∈ J} Y_j` be decompositions into open and closed subschemes and let `a : I → J` satisfy
`f(X_i) ⊆ Y_{a(i)}`, so that `f` restricts to `f_i : X_i ⟶ Y_{a(i)}`. **Stacks 0FDZ** asserts

  `A^p(X ⟶ Y) = ∏_{i ∈ I} A^p(X_i ⟶ Y_{a(i)})`.

This file builds the map `Ψ` from right to left and the isomorphism itself. Given a family `(c_i)`
of bivariant classes of degree `p` for the `f_i` and a test scheme `g : T ⟶ Y`, write
`T_j = g^{-1}(Y_j)`; the fibre product `X ×_Y T` then decomposes into the open and closed pieces
`X_i ×_{Y_{a(i)}} T_{a(i)}`, so a class on `X ×_Y T` is the same thing as a family of classes on
those pieces, and one may send `α ∈ A_k(T)` to the class whose restriction to the `i`-th piece is
`c_i ∩ α|_{T_{a(i)}}`. The source proof is exactly this, "because
`CH_{k-p}(X) = ∏_i CH_{k-p}(X_i)`". The map `Φ` from left to right is restriction to the pieces,
built in `StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.PieceRestriction`, and the two
round trips are proved here.

## Main definitions

* `DCAG.Chow.bivariantPieceAssemblyCap` — **Stacks 0FDZ**, the cap operation assembled from a
  family of bivariant classes on the pieces.
* `DCAG.Chow.IsBivariantPieceAssembly` — the assertion that a bivariant class for `f` is the one
  assembled from a given family of classes on the pieces.
* `DCAG.Chow.zeroSchemePiece`, `DCAG.Chow.zeroSchemePieceImmersion` — the `i`-th piece of the
  zero scheme of the section pulled back to `X ×_Y T`, and its inclusion.
* `DCAG.Chow.chowGroupZeroSchemePieceEquiv` — the product decomposition of the Chow groups of
  that zero scheme along the pieces.
* `DCAG.Chow.zeroSchemeTestPieceIso`, `DCAG.Chow.zeroSchemePieceComparison` — the two
  presentations of the `i`-th piece of the zero scheme on the test scheme, and the induced
  identification of the `i`-th piece of the zero scheme on `X ×_Y T`.
* `DCAG.Chow.bivariantPieceAssembly` — **Stacks 0FDZ**, the assembled class `Ψ((c_i))`.
* `DCAG.Chow.bivariantPieceAssemblyHom` — **Stacks 0FDZ**, the map `Ψ` as a homomorphism of
  groups.
* `DCAG.Chow.bivariantPieceEquiv` — **Stacks 0FDZ**, the isomorphism
  `A^p(X ⟶ Y) = ∏_{i ∈ I} A^p(X_i ⟶ Y_{a(i)})` of the tag.

## Main results

* `DCAG.Chow.bivariantPieceAssemblyCap_restrict` — the characterizing property of the assembled
  cap operation: its restriction to the `i`-th piece is `c_i ∩ α|_{T_{a(i)}}`.
* `DCAG.Chow.bivariantPieceAssemblyCap_add`, `_neg`, `_zero` — assembling is additive in the
  family of classes on the pieces.
* `DCAG.Chow.eq_of_isBivariantPieceAssembly` — the cap formula determines the assembled class,
  so the map `Ψ` of Stacks 0FDZ is well defined wherever it exists.
* `DCAG.Chow.IsBivariantPieceAssembly.add`, `.neg`, `.zero` — the characterization transports
  along the group operations, which is the assertion that `Ψ` is a homomorphism of groups wherever
  it is defined.
* `DCAG.Chow.bivariantPieceAssemblyCap_proper_naturality`,
  `DCAG.Chow.bivariantPieceAssemblyCap_flat_naturality` — the proper-pushforward and the
  flat-pullback axiom of Stacks 0B76 for the assembled cap operation.
* `DCAG.Chow.bivariantPieceAssemblyCap_gysin_naturality` — the Gysin axiom of Stacks 0B76 for
  the assembled cap operation.
* `DCAG.Chow.BivariantClass.cap_chowGroupRestrict` — the cap operation of a bivariant class
  commutes with restricting the test scheme along an open immersion, the flat-pullback axiom of
  Stacks 0B76 in relative dimension zero.
* `DCAG.Chow.isBivariantPieceAssembly_bivariantPieceRestriction` — `Ψ ∘ Φ = id`: a bivariant
  class is the one assembled from its restrictions to the pieces.
* `DCAG.Chow.bivariantPieceRestriction_bivariantPieceAssembly` — `Φ ∘ Ψ = id`: the restriction
  of an assembled class to the `i`-th piece is the `i`-th member of the family.

## Implementation notes

### No `@[stacks]` attribute on the product decomposition of the Chow groups

The identity `CH_k(X) = ∏_i CH_k(X_i)` is used without comment in the proof of Stacks 0FDZ and is
not the statement of that tag, so `DCAG.Chow.chowGroupPullbackPieceEquiv` and the geometric
lemmas it rests on are untagged, following
`StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.ChowGroup` and
`StacksFrontier.AlgebraicGeometry.Chow.ClopenDecomposition.OpenImmersionPieces`.

### Stacks 02S1 and 02S2 along the legs of a cartesian square are discharged, not carried

Restriction of Chow classes along an open immersion over the base,
`DCAG.Chow.chowGroupRestrict`, is unconditional, and its compatibility with proper pushforward
and with flat pullback in a cartesian square is proved in
`StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.SquarePushforward` and
`StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.SquareFlatPullback`. Stacks 02S1 is proved
in general in this repository, as
`DCAG.Chow.flatPullbackFactorsThroughRationalEquivalence_general` in
`StacksFrontier.AlgebraicGeometry.Chow.FlatPullback.GeneralRationalEquivalence`, exactly as Stacks
02S2 is, as `DCAG.Chow.properPushforwardFactorsThroughRationalEquivalence`.

Both sides of a naturality axiom for the assembled operation are compared piece by piece, and on
the `i`-th piece the morphism one pushes or pulls along is not `h` itself but its restriction
`DCAG.Chow.testPieceMap`, respectively the restriction `DCAG.Chow.piecePullbackMap` of the
given base change. The axioms of `DCAG.Chow.BivariantClass` quantify over 02S2 and 02S1 *for
the morphisms they mention*, so they supply nothing for those restrictions directly; but the
restrictions are themselves proper, respectively flat and locally of finite type, over the base
(being base changes of `h` along open immersions), so the general theorems above apply to them
outright. The transfer is therefore stated as a theorem rather than a hypothesis, as
`DCAG.Chow.ProperPushforwardFactorsOnPieces` and `DCAG.Chow.FlatPullbackFactorsOnPieces`: the
assertions that 02S2 and 02S1 descend along a base change by an open immersion.

Both are proved — `DCAG.Chow.properPushforwardFactorsOnPieces` and
`DCAG.Chow.flatPullbackFactorsOnPieces` — and substituted below rather than assumed.

### The two Gysin hypotheses, and why both are needed

The Gysin axiom of Stacks 0B76 for the assembled cap operation,
`DCAG.Chow.bivariantPieceAssemblyCap_gysin_naturality`, carries two further `Prop`s about a
`DCAG.Chow.GysinSystem` beyond the open-immersion case of Stacks 02TA that
`StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.PieceRestriction` already carries; both are
of the kind this development carries rather than proves.

Restricted to the `i`-th piece, that axiom has to compare the Gysin map the family supplies with
the one the system supplies on `X_i ×_{Y_{a(i)}} T_{a(i)}`. Two separate comparisons arise.

* Moving a restriction along an open immersion past a Gysin map. On the test scheme the relevant
  open immersion is the inclusion `ι_i` of `T_{a(i)}` in `T`, and the invertible module upstairs
  is `L` itself rather than a pullback, so the form of Stacks 02TA that applies is
  `DCAG.Chow.GysinSystem.IsNaturalUnderOpensRestriction`. It is incomparable with the form in
  which the module upstairs is a pullback along a structure morphism, for the reason in the next
  item; neither implies the other.
* Reconciling two invertible modules on one scheme. The Gysin axiom of `c_i` is stated for a
  module on the test scheme `T_{a(i)}` of `c_i`, so the module it forms on the piece of `X ×_Y T`
  is `(Scheme.Modules.pullback π_i).obj ((Scheme.Modules.pullback ι_i).obj L)` for the projection
  `π_i` of the piece, whereas restricting the Gysin map on `X ×_Y T` produces
  `(Scheme.Modules.pullback (π_i ≫ ι_i)).obj L`. The two are isomorphic, by
  `AlgebraicGeometry.Scheme.Modules.pullbackComp`, and *not* equal; since
  `DCAG.Chow.GysinSystem.chern` is **data** indexed by the module, the two Gysin maps are a
  priori unrelated. `DCAG.Chow.GysinSystem.IsNaturalUnderPullbackComp` is exactly the assertion
  that they agree. Note that their zero schemes *are* literally equal, by
  `DCAG.Chow.zeroScheme_pullback_pullback`, so no transport of subschemes is involved — only the
  Gysin map is at issue, and the isomorphism of modules does carry one section to the other, by
  `AlgebraicGeometry.pullbackGlobalSections_comp`.

Both are `Prop`s and both are satisfied by the genuine first Chern class rule, so substituting it
discharges them, exactly as for
`DCAG.Chow.GysinSystem.IsNaturalUnderBaseChangeIso`.

### The two round trips

`Ψ ∘ Φ = id` is the substance of the source proof: on the `i`-th piece it says that `c ∩ -`
commutes with restricting the test scheme to `T_{a(i)}`, which is the flat-pullback axiom of
Stacks 0B76 in relative dimension zero, where flat pullback is restriction of Chow classes
(`DCAG.Chow.BivariantClass.cap_chowGroupRestrict`); the source phrases the same step as flat
pullback followed by proper pushforward along `∐_{a(i) = j} X_i → X`. It carries no hypothesis
beyond the ones already listed, because Stacks 02S1 along an open immersion is
`DCAG.Chow.flatPullbackFactorsThroughRationalEquivalence_of_isOpenImmersion`.

`Φ ∘ Ψ = id` is the source's "immediate": by
`DCAG.Chow.bivariantPieceAssemblyCap_restrict` the assembled cap operation restricted to the
`i`-th piece of `X ×_Y (T' ⟶ Y_{a(i)} ⟶ Y)` is `c_i ∩ -`, the only bookkeeping being that the
piece of `T'` lying over `Y_{a(i)}` is the whole of `T'`, so the two presentations of the `i`-th
piece of the base change differ by an isomorphism over `T'`.

## References

* [Stacks Project, Tag 0FDZ](https://stacks.math.columbia.edu/tag/0FDZ)
* [Stacks Project, Tag 0B76](https://stacks.math.columbia.edu/tag/0B76)
* [Stacks Project, Tag 0F9Z](https://stacks.math.columbia.edu/tag/0F9Z)
-/

/-! ## This part

The first of the four parts of
`StacksFrontier.AlgebraicGeometry.Chow.BivariantDisjoint.PieceAssembly`; the overview above covers
all four. This part treats the pieces `X_i ×_{Y_{a(i)}} T_{a(i)}` of a base change and their
inclusions, the restrictions of a morphism of test schemes and of a base change of it to the
pieces, the product decomposition of the Chow groups of a base change along the pieces, the
descent of Stacks 02S2 and 02S1 along a base change by an open immersion, the two Gysin hypotheses
`DCAG.Chow.GysinSystem.IsNaturalUnderOpensRestriction` and
`DCAG.Chow.GysinSystem.IsNaturalUnderPullbackComp`, and the axioms of a bivariant class at a
test morphism presented by an equality. -/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### The pieces of a base change -/

/-- The canonical map between two base changes of `f` along a morphism of test schemes is an open
immersion as soon as that morphism is: it is a base change of it. -/
instance isOpenImmersion_bivariantBaseChangeMap {X Y T T' : Scheme.{u}} (f : X ⟶ Y) (g : T ⟶ Y)
    (q : T' ⟶ T) [IsOpenImmersion q] : IsOpenImmersion (bivariantBaseChangeMap f g q) :=
  MorphismProperty.IsStableUnderBaseChange.of_isPullback
    (isPullback_bivariantBaseChangeMap f g q) inferInstance

end DCAG.Chow

end
