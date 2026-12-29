/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/PointClosureFractionFieldOrder.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ChowHomologyAndChernClasses.DenominatorQuotients.ComponentOrder
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Limits
public import SchemeTheory.Schemes.Glueing.ProjectiveLine
public import SchemeTheory.Divisors.IdealSheafSections
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Preliminaries.Tags.StacksAttribute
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
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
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
public import Preliminaries.Topology.Dimension.DimensionFunctionIsCatenary
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.MorphismsOfSchemes.FiniteType.DimensionFormula
public import SchemeTheory.Varieties.Defs.Dimension.NoetherianFibre
public import Preliminaries.CommutativeAlgebra.DimensionFormula.OneGeneratorStep
public import Preliminaries.CommutativeAlgebra.DimensionFormula.GeneratorInduction
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Mathlib.Data.Finset.NatAntidiagonal
public import Mathlib.LinearAlgebra.TensorAlgebra.Grading
public import Mathlib.RingTheory.TwoSidedIdeal.Kernel
public import Mathlib.RingTheory.TwoSidedIdeal.Operations
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.Quotient.Defs
public import Mathlib.LinearAlgebra.TensorAlgebra.ToTensorPower
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.Module.LocalizedModule.Submodule
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.Ideal.Height
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.CategoryTheory.Core
public import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Dimension.Finite
public import Mathlib.RingTheory.FiniteLength
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.SimpleModule.Rank
public import Preliminaries.SitesAndSheaves.CechComplex
public import Mathlib.Algebra.Category.Grp.ZModuleEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Colimits
public import Mathlib.Algebra.Category.ModuleCat.FilteredColimits
public import Mathlib.Algebra.Category.ModuleCat.Limits
public import Mathlib.Algebra.Category.ModuleCat.Products
public import Mathlib.Algebra.Homology.Bifunctor
public import Mathlib.Algebra.Homology.Embedding.Extend
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.SheafCohomology.Cech
public import Mathlib.LinearAlgebra.TensorProduct.Map
public import Mathlib.LinearAlgebra.DirectSum.TensorProduct
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Sheaves.Sheaf
public import Mathlib.Tactic.Abel
public import Preliminaries.HomologicalAlgebra.Homology.TotalComplex
public import Mathlib.LinearAlgebra.TensorProduct.Basic
public import Mathlib.LinearAlgebra.Quotient.Bilinear
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.Flat.Domain
public import Mathlib.RingTheory.KrullDimension.Module
public import Mathlib.Algebra.Module.LocalizedModule.AtPrime
public import Mathlib.RingTheory.QuotSMulTop
public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.RingTheory.Support
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequence
public import Mathlib.RingTheory.KrullDimension.Field
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Basic
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.Function
public import Mathlib.Algebra.Module.Lattice
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
public import Mathlib.Algebra.Exact.Basic
public import Mathlib.RingTheory.Localization.Module
public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.Algebra.Category.CommAlgCat.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.QuasiFinite.Basic
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.Finiteness.Defs
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Noetherian.Defs
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.Existence
public import Mathlib.RingTheory.Localization.Finiteness
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Localization.FractionRing
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Mathlib.RingTheory.Artinian.Module
public import Mathlib.RingTheory.LocalProperties.Exactness
public import Mathlib.RingTheory.RamificationInertia.Inertia
public import Mathlib.RingTheory.TensorProduct.IsBaseChangePi
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Mathlib.Algebra.Module.LocalizedModule.IsLocalization
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Ideal.Maximal
public import Mathlib.RingTheory.Regular.IsSMulRegular
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Dimension
public import SchemeTheory.Divisors.ExceptionalChart
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.Divisors.ReesAlgebra.Proper
public import SchemeTheory.Divisors.Transform.GenericPoints
public import SchemeTheory.Varieties.GeometricFieldChange.QuasiFiniteCodimensionOne
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Characterization
public import Preliminaries.MoreOnAlgebra.Projective.Invertible
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.FiniteProjective
public import Preliminaries.CommutativeAlgebra.Module.LocallyFree.SheafBridge
public import Mathlib.RingTheory.KrullDimension.LocalRing
public import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
public import Mathlib.Topology.LocallyFinsupp
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.AlgebraicGeometry.Scheme
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Fraction fields and orders of vanishing along the height-one correspondence

The local algebraic reciprocity behind Stacks 0GU9 is stated at a two-dimensional Noetherian
local domain `A`: its summand at a height-one prime `𝔮` is built from the localization `A_𝔮`,
takes its arguments in the canonical fraction field `FractionRing A`, and measures an order of
vanishing in the residue field `κ(𝔮)` of `𝔮`, which is the fraction field of `A ⧸ 𝔮`. The
geometric form of the same summand, built at the integral closed subscheme `W = closure {x}` of
`X` with `A = 𝒪_{W, x''}`, speaks instead of the local ring `𝒪_{W, x'}` at the intermediate point,
of the residue field `κ(x)` of the generic point, and of the order of vanishing `Ring.ord` of a
germ. This file supplies the four identifications relating the two vocabularies, each with the
compatibility a transport consumes.

Two of them identify a field with a canonically presented fraction field, and so come from the
uniqueness of fraction fields: a localization of a ring at a multiplicative set is determined up
to a unique isomorphism over that ring, so any two presentations of it agree compatibly with the
maps from the ring. The other two are about the order of vanishing: `Ring.ordFrac` is transported
by a compatible pair of ring isomorphisms, and on a ring element it is `Ring.ord` of that
element.

## Restatements of private results of the base

* `DCAG.Chow.ordFrac_ringEquiv` restates `ordFrac_eq_of_ringEquiv` of
  `StacksFrontier.AlgebraicGeometry.Chow.DivisorTransport.Order`, which is `private` and so cannot
  be named from another module. That file's only public export,
  `DCAG.Chow.ord_functionFieldRingEquivOfIso`, is for an isomorphism of *schemes* and does not
  apply to a bare pair of ring isomorphisms. The proof is the same, except that the `Ring.ord`
  half is taken from the public `Ring.ord_ringEquiv` of
  `SchemeTheory.ChowHomologyAndChernClasses.DenominatorQuotients.ComponentOrder` instead of from the
  second `private` lemma of that file.

## What is carried

No further input is assumed. The two order statements need a one-dimensional Noetherian domain,
which is what makes the order of vanishing of Stacks 02MD defined; the two fraction-field
statements need integrality of the scheme, respectively the height-one correspondence of
`DCAG.Chow.heightOnePrimeEquivIntermediatePoint`, and nothing else.

Nothing here asserts Stacks 0GU9 or Stacks 0GUA, and nothing here identifies the two forms of a
summand of the displayed sum of Stacks 0GU9: the Milnor K-groups at the two fields are not
compared, and no chain group, differential or complex appears.

## Main results

* `DCAG.Chow.ordFrac_ringEquiv` — `Ring.ordFrac` is transported by an isomorphism of
  one-dimensional Noetherian domains together with a compatible isomorphism of their fraction
  fields.

## References

* [Stacks Project, Tag 01RV](https://stacks.math.columbia.edu/tag/01RV)
* [Stacks Project, Tag 02MD](https://stacks.math.columbia.edu/tag/02MD)
* [Stacks Project, Tag 02Q1](https://stacks.math.columbia.edu/tag/02Q1)
* [Stacks Project, Tag 0EAX](https://stacks.math.columbia.edu/tag/0EAX)
* [Stacks Project, Tag 0GU9](https://stacks.math.columbia.edu/tag/0GU9)
* [Stacks Project, Tag 0GUA](https://stacks.math.columbia.edu/tag/0GUA)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### The order of vanishing along an isomorphism of pairs -/

section OrdFrac

variable {R S K L : Type*} [CommRing R] [IsDomain R] [IsNoetherianRing R] [Ring.KrullDimLE 1 R]
  [CommRing S] [IsDomain S] [IsNoetherianRing S] [Ring.KrullDimLE 1 S] [Field K] [Algebra R K]
  [IsFractionRing R K] [Field L] [Algebra S L] [IsFractionRing S L]

/-- **`Ring.ordFrac` is transported by an isomorphism of pairs.** Let `e : R ≃+* S` be an
isomorphism of one-dimensional Noetherian domains and let `E : K ≃+* L` be an isomorphism of
their fraction fields carrying the image of `r` to the image of `e r` for every `r` in `R`. Then
`E` preserves the order of vanishing of Stacks 02MD.

Every element of `K` is a quotient of two nonzero elements of `R`, and `Ring.ordFrac` of such a
quotient is the quotient of the two values of `Ring.ord`, which `e` preserves by
`Ring.ord_ringEquiv`.

This restates the `private` lemma `ordFrac_eq_of_ringEquiv` of
`StacksFrontier.AlgebraicGeometry.Chow.DivisorTransport.Order`, which cannot be named from another
module; the only public export of that file is for an isomorphism of schemes. -/
theorem ordFrac_ringEquiv (e : R ≃+* S) (E : K ≃+* L)
    (h : ∀ r : R, E (algebraMap R K r) = algebraMap S L (e r)) (f : K) :
    Ring.ordFrac S (E f) = Ring.ordFrac R f := by
  obtain ⟨a, b, hb, rfl⟩ := IsFractionRing.div_surjective (A := R) f
  rw [map_div₀]
  simp only [h]
  have hb' : e b ∈ nonZeroDivisors S := map_mem_nonZeroDivisors e e.injective hb
  by_cases ha : a = 0
  · simp [ha]
  have ha₀ : a ∈ nonZeroDivisors R := mem_nonZeroDivisors_iff_ne_zero.mpr ha
  have ha' : e a ∈ nonZeroDivisors S := map_mem_nonZeroDivisors e e.injective ha₀
  rw [← IsFractionRing.mk'_mk_eq_div hb, ← IsFractionRing.mk'_mk_eq_div hb',
    Ring.ordFrac_eq_div S ⟨e a, ha'⟩ ⟨e b, hb'⟩, Ring.ordFrac_eq_div R ⟨a, ha₀⟩ ⟨b, hb⟩,
    Ring.ordMonoidWithZeroHom_eq_ord ha', Ring.ordMonoidWithZeroHom_eq_ord ha₀,
    Ring.ordMonoidWithZeroHom_eq_ord hb', Ring.ordMonoidWithZeroHom_eq_ord hb,
    ← Ring.ord_ringEquiv e a, ← Ring.ord_ringEquiv e b]

end OrdFrac

end DCAG.Chow

end
