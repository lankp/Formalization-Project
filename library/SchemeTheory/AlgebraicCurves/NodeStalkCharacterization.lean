/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/NodeStalkCharacterization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.MvPowerSeries.Substitution
public import Mathlib.RingTheory.PowerSeries.Basic
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.Separable
public import Mathlib.LinearAlgebra.TensorPower.Symmetric
public import Mathlib.RingTheory.AdicCompletion.Algebra
public import Mathlib.RingTheory.AdicCompletion.Basic
public import Mathlib.RingTheory.AdicCompletion.Functoriality
public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.RingTheory.AdicCompletion.Topology
public import Mathlib.RingTheory.Ideal.Cotangent
public import Mathlib.RingTheory.KrullDimension.Zero
public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.MvPowerSeries.Derivative
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.Topology.Algebra.Nonarchimedean.AdicTopology
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.Localization.LocalizationLocalization
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Preliminaries.CommutativeAlgebra.HilbertSamuel.DimensionTheorem
public import Mathlib.Algebra.Module.LocalizedModule.Exact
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
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.WittVector.IsPoly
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
public import Mathlib.Tactic.ReduceModChar
public import Mathlib.Topology.Sheaves.Init
public import Std.Tactic.BVDecide.Normalize.Prop
public import Preliminaries.CommutativeAlgebra.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.Artinian.Basic
public import Preliminaries.CommutativeAlgebra.Depth.Criteria
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Preliminaries.CommutativeAlgebra.Depth.Dimension
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.Linear
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Support
public import Preliminaries.CommutativeAlgebra.Localization.FractionRing
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Preliminaries.CommutativeAlgebra.Serre.Reduced
public import Preliminaries.CommutativeAlgebra.Separable.Defs
public import Preliminaries.CommutativeAlgebra.Separable.TFAE
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Basic
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.CoefficientRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.PowerSeriesRing
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.CohenStructureTheorem.RegularSubring
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
public import Mathlib.RingTheory.Ideal.UFD
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.UniqueFactorizationDomain.NormalizedFactors
public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Criteria
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.GoodElement
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.DimensionDrop
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Module.RegularSequenceExtension
public import Preliminaries.CommutativeAlgebra.Ideal.AssociatedPrime.Defs
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.Basic
public import Preliminaries.MoreOnAlgebra.RegularLocalRing.UniqueFactorization
public import Preliminaries.CommutativeAlgebra.Support.Basic
public import Mathlib.LinearAlgebra.Dimension.OrzechProperty
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Preliminaries.MoreOnAlgebra.LocalRings.SquareZeroLifting
public import Preliminaries.MoreOnAlgebra.LocalRings.ArtinianSmallExtensions
public import Preliminaries.MoreOnAlgebra.LocalRings.LiftingCriterion
public import Preliminaries.MoreOnAlgebra.LocalRings.CoefficientFieldsAndRegularity
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.SimpleRing.Principal
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Preliminaries.CommutativeAlgebra.CohenRing
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.RegularIsQuasiRegular
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.QuotientByPrefix
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.FlatBaseChangeAndLocalConverse
public import Preliminaries.CommutativeAlgebra.Sequence.QuasiRegular.Basic.SpreadToStandardOpen
public import Preliminaries.CommutativeAlgebra.Depth.AlgebraMap
public import Preliminaries.CommutativeAlgebra.MvPowerSeries.RegularLocal
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.PowerSeriesSurjection
public import Preliminaries.CommutativeAlgebra.AdicCompletion.NoetherianRing.CompleteNoetherian
public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.Nagata.CompleteLocalRing
public import Preliminaries.CommutativeAlgebra.Nagata.Defs
public import Mathlib.RingTheory.SimpleModule.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Length
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Defs
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.ProductOfDomains
public import Preliminaries.CommutativeAlgebra.Nagata.IntegralClosure
public import Preliminaries.CommutativeAlgebra.Nagata.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Noetherian.Spec
public import Preliminaries.CommutativeAlgebra.Support.Finite
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.Tactic.ComputeDegree
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.Artinian.Ring
public import Mathlib.LinearAlgebra.Transvection.Basic
public import Mathlib.Algebra.Polynomial.Degree.IsMonicOfDegree
public import Mathlib.RingTheory.Polynomial.Resultant.Basic
public import Mathlib.Algebra.QuadraticAlgebra.NormDeterminant
public import Mathlib.RingTheory.Discriminant
public import Mathlib.Algebra.Group.Subgroup.Actions
public import Mathlib.Algebra.Group.Subgroup.Even
public import Mathlib.GroupTheory.GroupAction.Defs
public import Mathlib.Algebra.Polynomial.Module.TensorProduct
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.RingTheory.Norm.Transitivity
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeFree
public import Mathlib.RingTheory.Trace.Defs
public import Mathlib.LinearAlgebra.Dimension.Free
public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Nakayama
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Ring
public import Mathlib.LinearAlgebra.Dimension.DivisionRing
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.MoreOnAlgebra.Variety.CompleteLocal.StrictlyHenselian
public import Mathlib.RingTheory.Ideal.Quotient.ChineseRemainder
public import Mathlib.RingTheory.Ideal.Maps
public import Preliminaries.CommutativeAlgebra.DiscreteValuationRing.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Criteria
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.EtaleSection
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.QuasiFiniteSplit
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ArtinianIdempotents
public import Preliminaries.CommutativeAlgebra.Henselian.FiniteType.Basic.ProductOfLocalRings
public import Preliminaries.CommutativeAlgebra.NoetherNormalization.Basic
public import Mathlib.RingTheory.AdicCompletion.AsTensorProduct
public import Mathlib.RingTheory.KrullDimension.Regular
public import Preliminaries.MoreOnAlgebra.Variety.DeltaInvariant.Henselization
public import Mathlib.Algebra.Algebra.Tower
public import Mathlib.RingTheory.Flat.TorsionFree
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.CuttingByNonzerodivisor
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.MinimalPrimes
public import Preliminaries.CommutativeAlgebra.AnalyticallyUnramified.Criteria.NagataDomain
public import Mathlib.RingTheory.FiniteType
public import Preliminaries.MoreOnAlgebra.IPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuotEquivMapPow
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.PrincipalLocalization
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.AdicCompletion
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.FormalGlueingModuleProperties.MonoidalStructure
public import Preliminaries.MoreOnAlgebra.Localization.Glueing.FormalGlueingModuleProperties.Properties
public import Preliminaries.MoreOnAlgebra.Localization.Idempotent
public import Preliminaries.MoreOnAlgebra.Idempotents.Lifting
public import Preliminaries.CommutativeAlgebra.Localization.Glueing.IdealPowerTorsion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.SmulTopPow
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.RingTheory.Adjoin.Polynomial.Basic
public import Mathlib.RingTheory.Finiteness.Projective
public import Preliminaries.CommutativeAlgebra.Etale.Basic.FirstProperties
public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Order.Ring.Nat
public import Mathlib.Order.SuccPred.Nat
public import Mathlib.Tactic.Abel
public import Mathlib.RingTheory.RingHom.Etale
public import Preliminaries.CommutativeAlgebra.TensorProduct.IsBaseChangeSpan
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.NumberTheory.Padics.RingHoms
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.RingTheory.Etale.Basic
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.RingTheory.TotallySplit
public import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.CommutativeAlgebra.AdicCompletion.OfTensorProductBijective
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
public import Preliminaries.CommutativeAlgebra.DimensionFormula.OneGeneratorStep
public import Preliminaries.CommutativeAlgebra.DimensionFormula.GeneratorInduction
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Stability
public import Preliminaries.CommutativeAlgebra.KrullDimension.IntegralExtension
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Data.Finset.Card
public import Mathlib.RingTheory.AdicCompletion.RingHom
public import Mathlib.RingTheory.Finiteness.Ideal
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
public import Mathlib.RingTheory.Ideal.GoingDown
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import Mathlib.RingTheory.LocalProperties.Reduced
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.QuasiFinite.Weakly
public import Mathlib.RingTheory.Smooth.AdicCompletion
public import Mathlib.RingTheory.Support
public import Mathlib.RingTheory.Unramified.LocalRing
public import Mathlib.RingTheory.Unramified.LocalStructure
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TensorProduct
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TensorProduct
public import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.BaseChange
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import Preliminaries.MoreOnAlgebra.Branches.Completion.BranchCounts
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.QuasiFinite
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FiniteProduct
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.LeadingTerm
public import Preliminaries.CommutativeAlgebra.CompleteLocalRing.Noetherian.FGMaximalIdeal
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.FiniteType
public import SchemeTheory.PropertiesOfSchemes.NagataNormalization.LocalProperty
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Nodes on a curve from the delta invariant and the number of geometric branches

For a point `x` of a scheme `X` locally of finite type over a field `k` and of dimension one, the
local ring `𝒪_{X,x}` is a nodal `k`-algebra exactly when the residue field is separable over `k`,
the local ring is reduced, its delta invariant is one and it has two geometric branches.

The algebraic equivalence is
`DCAG.Curves.isNodalAlgebra_iff_deltaInvariant_eq_one_and_two_geometricBranches`, which asks in
addition that the local ring be Nagata and one-dimensional.  Both of those are supplied here from
the hypotheses on the scheme: the Nagata property because a scheme locally of finite type over a
field is Nagata and the Nagata property passes to localizations, and the dimension because the
dimension of a local ring of `X` is bounded by the dimension of `X` while a reduced local ring of
delta invariant one is not a field.

This file also records the implication from the geometric form of the node condition — every point
of `X_{k̄}` above `x` is an ordinary double point — to the node condition itself, which is an
existential over such points together with closedness of `x`.

## Main results

* `AlgebraicGeometry.ringKrullDim_stalk_le_topologicalKrullDim` — a local ring of a scheme has
  dimension at most that of the scheme.

## Implementation notes

The `k`-algebra structure on `𝒪_{X,x}` is the one induced by the germ of the structure morphism at
`x`, and the `k`-algebra structure on `κ(x)` is induced from it by the residue map; the latter is
definitionally the algebra structure `IsLocalRing.ResidueField.algebra` obtains from the former, so
the separability clause is the same statement in either spelling.

The base change in `DCAG.Curves.isNode_of_forall_isOrdinaryDoublePoint` always has a point above
`x`, because `Spec` of a field is a one-point space and the underlying map of a fibre product of
schemes surjects onto the fibre product of the underlying spaces.

## References

* [Stacks Project, Tag 0C4A](https://stacks.math.columbia.edu/tag/0C4A)
* [Stacks Project, Tag 0C4D](https://stacks.math.columbia.edu/tag/0C4D)
* [Stacks Project, Tag 035B](https://stacks.math.columbia.edu/tag/035B)
* [Stacks Project, Tag 032U](https://stacks.math.columbia.edu/tag/032U)
* [Stacks Project, Tag 04MU](https://stacks.math.columbia.edu/tag/04MU)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry IsLocalRing

universe u v

namespace AlgebraicGeometry

/-- **The dimension of a local ring of a scheme is at most the dimension of the scheme.**  The
dimension of the scheme is the supremum of those of its local rings (Stacks Tag 04MU). -/
@[ega "IV 5.1.4" "partial"]
theorem ringKrullDim_stalk_le_topologicalKrullDim {X : Scheme.{u}} (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  rw [topologicalKrullDim_eq_iSup_krullDimOfRing_stalk]
  exact le_iSup_of_le x le_rfl

end AlgebraicGeometry

end
