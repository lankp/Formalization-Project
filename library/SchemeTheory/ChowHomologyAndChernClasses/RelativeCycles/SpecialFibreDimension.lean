/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/RelativeCycles/SpecialFibreDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.ClosedSubscheme
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.Pasting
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
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import SchemeTheory.Schemes.IdealSheafEqToHom
public import SchemeTheory.Schemes.Properties.ReducedClosedSubscheme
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
public import SchemeTheory.EtaleCohomology.StalkEquivalence.FieldFiber
public import SchemeTheory.MorphismsOfSchemes.F6Rank128.FiberDimension
public import SchemeTheory.MorphismsOfSchemes.FiniteLocallyFreeRank.BaseChange
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBounded
public import SchemeTheory.MorphismsOfSchemes.FibreDimension.UniversallyBoundedBaseChange
public import SchemeTheory.Varieties.Defs.Dimension.NonemptyOpen
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import SchemeTheory.Varieties.Defs.Fibre
public import SchemeTheory.Descent.FpqcLocalAtTarget
public import SchemeTheory.MoreOnMorphisms.Basic
public import SchemeTheory.Varieties.Defs.Dimension.Components
public import Preliminaries.Topology.Dimension.LocalKrullDim
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.JacobsonDimension
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import Mathlib.CategoryTheory.Abelian.SerreClass.Basic
public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.CoherentWeakSerre
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Weak
public import Mathlib.CategoryTheory.Abelian.Subcategory
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import Preliminaries.SheavesOfModules.Morphisms.Support.Defs
public import Preliminaries.SheavesOfModules.SupportSection
public import Preliminaries.SheavesOfModules.Exactness
public import Preliminaries.SheavesOfModules.Support
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import Preliminaries.SheavesOfModules.CoherentAbelian.Basic
public import Preliminaries.HomologicalAlgebra.Abelian.SerreClass.Basic
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.MorphismsOfSchemes.Support.PullbackSkyscraper
public import Preliminaries.Topology.Dimension.Equidimensional
public import Preliminaries.SheavesOnSpaces.RingedSpace.ModulePullbackStalkAdjunction
public import SchemeTheory.CohomologyOfSchemes.AffineBaseChangeIso.Reduction
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
public import SchemeTheory.ChowHomologyAndChernClasses.Setup.Field
public import SchemeTheory.Varieties.Defs.Dimension.Catenary
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.ModuleFamily
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.PropertiesOfSchemes.FiniteTypePullbackScheme
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentPullbackScheme
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FinitePresentationStalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorStalkRingedSpace
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Multiplicity
public import SchemeTheory.MoreOnMorphisms.FibreStalk
public import SchemeTheory.Divisors.Reflexive.Basic
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.TensorProduct.Quotient
public import Preliminaries.SheavesOfModules.TensorCoherence.Basic
public import SchemeTheory.RelativeCycles.Chow.RelativeCycles.ModuleRestriction
public import SchemeTheory.Descent.GermSourceAndTarget.Flat
public import SchemeTheory.FunctorsAndMorphisms.Duality.ProjectionFormulaLocal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import SchemeTheory.MorphismsOfSchemes.Flat.AffinePushforward
public import Preliminaries.CohomologyOfSheaves.ProjectionFormulaMap.Basic
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackTensorComparisonIso
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.UnderlyingMap
public import Mathlib.RingTheory.Valuation.ValuationRing
public import SchemeTheory.Schemes.Limits.ReducedInducedSubscheme
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import Preliminaries.CommutativeAlgebra.RelativeDimension.Semicontinuity
public import Preliminaries.CommutativeAlgebra.KrullDimension.FiniteTypeNeTop
public import Preliminaries.CommutativeAlgebra.RelativeDimension.QuasiFiniteAffineSpace
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The dimension of the special fibre of a schematic closure

Let `R` be a discrete valuation ring with fraction field `K` and residue field `κ`, let
`f : X ⟶ Spec R` be locally of finite type and let `Z ⊆ X_K` be the integral closed subscheme of
the generic fibre whose generic point is `ξ`, of dimension `r`. Write `\overline{Z} ⊆ X` for the
scheme-theoretic image of `Z` and `\overline{Z}_κ ⊆ X_κ` for its special fibre. This file proves
that `\overline{Z}_κ` is again equidimensional of dimension `r` as soon as it is nonempty: every
generic point of it has dimension `r` over `κ`.

The scheme `\overline{Z}` is irreducible, being the reduced closure of the image of `ξ`, and the
structure morphism `q : \overline{Z} ⟶ Spec R` is locally of finite type. If `\overline{Z}_κ` is
nonempty then `q` is moreover surjective: its image contains the generic point of `Spec R`,
because `\overline{Z}` contains the image of `ξ`, and it contains the closed point, because
`\overline{Z}_κ` is nonempty; and a prime ideal of a discrete valuation ring is either zero or
maximal, so these are all the points of `Spec R`. The fibre of `q` over the generic point is `Z`
and its fibre over the closed point is `\overline{Z}_κ`, so the assertion is exactly Tag 0B2J:
the special fibre of a surjective morphism locally of finite type from an irreducible scheme to
the spectrum of a valuation ring is equidimensional of the dimension of the generic fibre.

## Implementation notes

The two identifications of fibres are packaged as a single homeomorphism
`DCAG.Chow.comapFiberHomeo`: for an ideal sheaf `I` on `Y` and a morphism `p : Y ⟶ S`, the
inverse image of `I` in the fibre of `p` over `t` and the fibre over `t` of the structure
morphism of the closed subscheme cut out by `I` are both the fibred product of
`I.subscheme ⟶ Y` and `Spec κ(t) ⟶ S` over `S`. Taking `t` to be the generic point of `Spec R`
identifies `Z` with a fibre of `q`, and taking `t` to be the closed point identifies
`\overline{Z}_κ` with the other one.

Passing between the topological dimension of a closed subscheme and the relative dimension of a
point is Tag 02QO, in the form `DCAG.Chow.topologicalKrullDim_eq_relativeDimension_toNat`; the
dimension function of the Chow situation on the spectrum of a field vanishes identically, so the
relative dimension there is a transcendence degree and in particular nonnegative.

## References

* [Stacks Project, Tag 0B2J](https://stacks.math.columbia.edu/tag/0B2J)
* [Stacks Project, Section 0H4H](https://stacks.math.columbia.edu/tag/0H4H)
* [Stacks Project, Tag 02QO](https://stacks.math.columbia.edu/tag/02QO)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### Closed subschemes and their supports -/

/-- The closed subscheme cut out by an ideal sheaf is homeomorphic to the support of that ideal
sheaf: the inclusion of the subscheme is a closed embedding with that range. -/
public def subschemeHomeoSupport {Y : Scheme.{u}} (I : Y.IdealSheafData) :
    I.subscheme ≃ₜ (I.support : Set Y) :=
  (Homeomorph.Set.univ I.subscheme).symm.trans <|
    (I.subschemeι.isClosedEmbedding.isEmbedding.homeomorphImage _).trans
      (Homeomorph.setCongr (by rw [Set.image_univ, I.range_subschemeι]))

/-- A closed subscheme has the topological dimension of its support. -/
public theorem topologicalKrullDim_subscheme {Y : Scheme.{u}} (I : Y.IdealSheafData) :
    topologicalKrullDim I.subscheme = topologicalKrullDim (I.support : Set Y) :=
  (subschemeHomeoSupport I).isHomeomorph.topologicalKrullDim_eq

end DCAG.Chow

end
