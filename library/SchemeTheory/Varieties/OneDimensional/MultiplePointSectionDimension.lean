/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Variety/OneDimensional/MultiplePointSectionDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.Cohomology.ZeroDimensionalSupport.Vanishing
public import SchemeTheory.Varieties.CurveDegreeTensor.Devissage
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.CanonicalSectionZeroScheme
public import SchemeTheory.Divisors.EffectiveCartier.Difference
public import SchemeTheory.Divisors.InvertibleSheafPullback
public import SchemeTheory.Divisors.RegularSectionCorrespondence
public import Preliminaries.CohomologyOfSheaves.Torsors.TensorOfGeneratorTorsors
public import SchemeTheory.Varieties.CurveLocalRing.EffectiveCartier
public import SchemeTheory.Divisors.DivisorSum.Basic
public import SchemeTheory.Divisors.CanonicalSectionNonvanishing
public import Mathlib.AlgebraicGeometry.IdealSheaf.Functorial
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import SchemeTheory.ChowHomologyAndChernClasses.ChernCap42.DivisorOfSection
public import Mathlib.AlgebraicGeometry.FunctionField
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
public import SchemeTheory.Divisors.Meromorphic.Denominators
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import SchemeTheory.Divisors.FittingIdeals.Basic
public import Mathlib.Topology.LocallyFinite
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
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
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackInvertible.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ChernComponent.Trivialization
public import SchemeTheory.Divisors.Chow.GysinConstruction.ZeroScheme
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicCascade.Quasicoherent
public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.FieldTheory.FinTrdeg
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Stalks
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.Basic
public import SchemeTheory.Varieties.ComponentMultiplicity.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.ZeroSchemePullback.LocalEquation
public import SchemeTheory.Divisors.Chow.ZeroSchemePullback.Factorization
public import SchemeTheory.Divisors.EffectiveCartierWeilDivisor
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Data.ENat.BigOperators
public import Mathlib.LinearAlgebra.TensorProduct.Quotient
public import Mathlib.RingTheory.KrullDimension.Regular
public import Mathlib.RingTheory.Localization.Algebra
public import Mathlib.RingTheory.Nakayama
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
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Basic
public import SchemeTheory.ChowHomologyAndChernClasses.CoherentCycle.Support
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalence.FlatPullbackPrincipalDivisor
public import SchemeTheory.Divisors.EffectiveCartier.Codimension
public import SchemeTheory.Divisors.CoherentPullback.Basic
public import SchemeTheory.Divisors.AssociatedPoints.PullbackStalk
public import Preliminaries.SheavesOfModules.Divisors.AssociatedPoints.Support
public import SchemeTheory.Divisors.EffectiveCartierAffineLocal
public import SchemeTheory.GroupoidSchemes.IdealSheafComap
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
public import SchemeTheory.Divisors.MeromorphicSectionsConstant
public import SchemeTheory.Divisors.ZeroSchemeData
public import SchemeTheory.PropertiesOfSchemes.AlgebraicGeometry.Properties.Noetherian
public import SchemeTheory.Divisors.ConstantGenericStalk
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.Divisors.ZeroSchemeCanonicalSection
public import SchemeTheory.PropertiesOfSchemes.QuasiAffineNonvanishing.Basic
public import SchemeTheory.Varieties.Curve.NonpositiveDegreeSection
public import SchemeTheory.Varieties.Curve.SectionDegree

/-!
# The sections of a multiple of a closed point on a curve

Let `k` be a field, let `Y` be a proper curve over `k` which is locally Noetherian and integral,
and let `y` be a closed point of `Y` at which the local ring `𝒪_{Y,y}` is a discrete valuation
ring. Then `(N+1)·y` is an effective Cartier divisor, and for the inclusion `i` of its closed
subscheme

`dim_k H⁰(Y, i_* i^* 𝒪_Y((N+1)y)) ≥ N + 1`.

This is clause (2) of [Stacks, Tag 0AYT] in the shape the proof of [Stacks, Tag 0A27] consumes:
it is exactly the predicate `AlgebraicGeometry.MultiplePointSectionDimension` carried as a
hypothesis by `AlgebraicGeometry.isAffineOpen_compl_singleton_of_isCurve` and
`AlgebraicGeometry.isAffine_or_isProjectiveMorphism`, instantiated at the point the proof of
Tag 0A27 picks. Nothing is assumed: the statement below has no hypotheses beyond the geometry.

## The argument

The source computes `H⁰(Y, 𝒪_{n·y})` as `𝒪_{Y,y}/(π^n)` for `π` a uniformizer and reads the
bound off the `k`-linear independence of `1, π, …, π^{n-1}`. The proof here is that count done
through degrees, all three ingredients of which this library has:

* the module in the statement is the restriction of `𝒪_Y(D)` to the zero scheme of the canonical
  section `1_D`, and that zero scheme is `D` itself ([Stacks, Tag 01X0]), so
  `AlgebraicGeometry.invertibleCurveDegree_eq_finrank_cohomologyOverField_zero_zeroScheme` —
  the identity underlying part (1) of [Stacks, Tag 0B40] — says that the dimension of its `H⁰`
  *is* the degree of `𝒪_Y(D)`, the cohomology on `D` and on `Y` agreeing because `i` is a closed
  immersion;
* the degree is additive in sums of divisors, since `𝒪_Y(D + D') ≅ 𝒪_Y(D) ⊗ 𝒪_Y(D')`
  ([Stacks, Tag 02OP]) and the degree is additive in tensor products ([Stacks, Tag 0AYX]);
  by induction `deg 𝒪_Y((N+1)y) = (N+1) · deg 𝒪_Y(y)`;
* `deg 𝒪_Y(y) ≥ 1`, because the canonical section of `𝒪_Y(y)` vanishes somewhere — its zero
  scheme is the reduced point `y`, which is nonempty — which is part (2) of
  [Stacks, Tag 0B40].

## Main results

The elided prefix throughout is `AlgebraicGeometry`.

* `divisorInvertibleDegree`: the degree of `𝒪_X(D)` as a function of the ideal sheaf `D` alone.

## Implementation notes

**Why `divisorInvertibleDegree` exists.** `AlgebraicGeometry.invertibleCurveDegree` takes the
invertibility of its module as an instance argument, and the module here is
`DCAG.Divisors.modulesInvertibleSheaf D`, whose invertibility instance is derived from
`DCAG.Divisors.IsEffectiveCartierDivisor D`. Rewriting the divisor — which the induction on
`n` does, by `pow_succ` — therefore has to move an instance whose type mentions the term being
rewritten, and `rw` refuses the resulting motive. `divisorInvertibleDegree` is the body of
`AlgebraicGeometry.invertibleCurveDegree` at `𝒪_X(D)` with no instance argument at all, equal to
it by `rfl` (`invertibleCurveDegree_eq_divisorInvertibleDegree`), and `pow_succ` rewrites inside
it without incident.

**Two spellings of `𝒪_X(D)`.** `DCAG.Divisors.invertibleSheaf` is written over `X.sheaf.obj`
and `DCAG.Divisors.invertibleSheaf'` over `X.presheaf`; the two are equal by `rfl` but are not
interchangeable for `rw` or for instance search. `DCAG.Divisors.invertibleSheafSumIso` is
stated at the primed spelling and the statements below at the unprimed one, so the comparison
`𝒪_X(D) ⊗ 𝒪_X(D') ≅ 𝒪_X(D + D')` is consumed by giving it a declared type rather than by
rewriting with it; the same is true of `DCAG.Divisors.sumSheaf` against the `tensorSheaf` that
[Stacks, Tag 0AYX] is stated with, and of the invertibility of `sumSheaf`, which is registered
only at the `X.sheaf.obj` index and has to be re-bound at the other.

**No `@[stacks]` attribute.** Clause (2) of [Stacks, Tag 0AYT] is the decomposition
`H⁰ = ⨁_{x ∈ Supp} ℱ_x`, which is proved at
`AlgebraicGeometry.cohomologyOverFieldZeroEquivDirectSumSuppStalk`; what is proved here is the
lower bound on the dimension that the proof of [Stacks, Tag 0A27] reads off it in one special
case, and it is neither that clause nor Tag 0A27.

## References

* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
* [Stacks Project, Tag 0A27](https://stacks.math.columbia.edu/tag/0A27)
* [Stacks Project, Tag 0B40](https://stacks.math.columbia.edu/tag/0B40)
* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 02OP](https://stacks.math.columbia.edu/tag/02OP)
* [Stacks Project, Tag 01X0](https://stacks.math.columbia.edu/tag/01X0)
* [Stacks Project, Tag 01WT](https://stacks.math.columbia.edu/tag/01WT)
* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open DCAG.Divisors

universe u

namespace AlgebraicGeometry

/-! ### The degree of `𝒪_X(D)` as a function of `D` -/

/-- **The degree of `𝒪_X(D)` on a scheme over `k`**, as a function of the ideal sheaf `D` alone:
the alternating sum of the dimensions of `Hⁿ(X, 𝒪_X(D))` minus the same sum for the structure
sheaf. This is the body of `AlgebraicGeometry.invertibleCurveDegree` at
`DCAG.Divisors.modulesInvertibleSheaf D`, with the invertibility instance — which that
definition does not use — removed, so that the divisor can be rewritten inside it. -/
noncomputable def divisorInvertibleDegree (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) (D : X.IdealSheafData) : ℤ :=
  (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k (cohomologyOverField k f (modulesInvertibleSheaf D) n) : ℤ)) -
    (∑ᶠ n : ℕ, (-1 : ℤ) ^ n *
      (Module.finrank k
        (cohomologyOverField k f (SheafOfModules.unit X.ringCatSheaf) n) : ℤ))

/-- `DCAG.Divisors.modulesInvertibleSheaf D` has `AlgebraicGeometry.divisorInvertibleDegree` as
its degree: the two definitions have the same body. -/
theorem invertibleCurveDegree_eq_divisorInvertibleDegree (k : Type u) [Field k] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of k)) [IsProper f] (hdim : topologicalKrullDim X ≤ 1)
    (D : X.IdealSheafData)
    [SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 (modulesInvertibleSheaf D)] :
    invertibleCurveDegree k f hdim (modulesInvertibleSheaf D) =
      divisorInvertibleDegree k f D := rfl

end AlgebraicGeometry

end
