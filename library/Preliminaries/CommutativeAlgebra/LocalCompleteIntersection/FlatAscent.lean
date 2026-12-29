/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCompleteIntersection/FlatAscent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.AdicCompletion.PermanenceOfProperties
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.EssFiniteType.TensorLocalization
public import Preliminaries.CommutativeAlgebra.Flat.NormalFibres
public import Mathlib.RingTheory.Smooth.Quotient
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.AdicCompletion.FiniteAlgebra
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.MoreOnAlgebra.Perfect.FibreDescent
public import Preliminaries.MoreOnAlgebra.Perfect.Module
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Coherent
public import Mathlib.Algebra.Category.ModuleCat.ProjectiveDimension
public import Mathlib.RingTheory.FiniteType
public import Mathlib.RingTheory.Ideal.Quotient.Noetherian
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.LinearAlgebra.Basis.VectorSpace
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.Ideal.Quotient.PowTransition
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.AlgebraicTopology.SimplexCategory.Basic
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Limits.FunctorCategory.EpiMono
public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Monoidal.Tor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.RingTheory.Flat.CategoryTheory
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.TorShift
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Horseshoe
public import Preliminaries.CommutativeAlgebra.Tor.Balancing.Naturality
public import Mathlib.RingTheory.GradedAlgebra.RingHom
public import Mathlib.RingTheory.Ideal.Operations
public import Preliminaries.DividedPowerAlgebra.TateResolution.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.Homology.GradedAlgebra
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.LinearAlgebra.FreeModule.Basic
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.Tactic.Module
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Mathlib.Algebra.Category.ModuleCat.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.RingTheory.GradedAlgebra.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.GradedPolynomial
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.OneVariableLift
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.FiniteVariable
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.DirectLimit
public import Preliminaries.DividedPowerAlgebra.TateResolution.SetVariableExtension.Construction.Existence
public import Preliminaries.DividedPowerAlgebra.TateResolution.SquareZeroLiftStage
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MappingProperty
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.MixedStage
public import Preliminaries.DividedPowerAlgebra.TateResolution.TowerPresentation.Presentation
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.KoszulRegularQuotient
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.Concatenation.GeneratorIndependence
public import Preliminaries.MoreOnAlgebra.RingTheory.Koszul.Quasiregular
public import Mathlib.Algebra.Module.SpanRankOperations
public import Preliminaries.CommutativeAlgebra.Module.IdealSmulTop
public import Preliminaries.MoreOnAlgebra.Descent
public import Preliminaries.MoreOnAlgebra.Ideal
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
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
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
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroTor
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.SquareZeroCriterion
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.FibreCriteria
public import Preliminaries.CommutativeAlgebra.Flat.LocalCriteria.TorAndNilpotentDescent
public import Preliminaries.MoreOnAlgebra.FlatQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.RegularRing.GlobalDimension
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.AdicCompletion.QuasiFinite
public import Preliminaries.CommutativeAlgebra.Syntomic.RelativeGlobalCompleteIntersection
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local complete intersections ascend along flat maps with complete intersection fibres

Let `R → S` be a flat map of Noetherian rings. If `R` is a local complete intersection and every
localization at a prime of every fibre ring `κ(𝔭) ⊗_R S` is a complete intersection, then `S` is
a local complete intersection. Consequently a syntomic algebra over a local complete intersection
ring is a local complete intersection ring, and a Noetherian algebra over a field which is a local
complete intersection stays one after base change along a finitely generated extension of the
ground field.

## Main results

* `LocalCompleteIntersection.isCompleteIntersectionRing_of_isRegularLocalRing` and
  `LocalCompleteIntersection.isLocalCompleteIntersectionRing_of_isRegularRing`: a regular local
  ring is a complete intersection and a regular ring is a local complete intersection.

## References

* [Stacks Project, Tag 09Q7](https://stacks.math.columbia.edu/tag/09Q7)
* [Stacks Project, Tag 0339](https://stacks.math.columbia.edu/tag/0339)
* [Stacks Project, Tag 0AGX](https://stacks.math.columbia.edu/tag/0AGX)
* [Stacks Project, Tag 00SW](https://stacks.math.columbia.edu/tag/00SW)
* [Stacks Project, Tag 07BV](https://stacks.math.columbia.edu/tag/07BV)
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence

open scoped TensorProduct

universe u

namespace LocalCompleteIntersection

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A regular local ring is a complete intersection. -/
@[ega "IV 19.3.1"]
theorem isCompleteIntersectionRing_of_isRegularLocalRing (A : Type u) [CommRing A]
    [IsRegularLocalRing A] : IsCompleteIntersectionRing A := by
  let C := AdicCompletion (maximalIdeal A) A
  let : IsRegularLocalRing C :=
    isRegularLocalRing_iff_adicCompletion_maximalIdeal.mp inferInstance
  refine ⟨C, inferInstance, inferInstance, RingHom.id C, Function.surjective_id,
    isLocalHom_id C, [], IsRegular.nil C C, ?_⟩
  simp only [Ideal.ofList_nil]
  exact ((RingHom.injective_iff_ker_eq_bot (RingHom.id C)).mp fun _ _ h => h).symm

/-- A regular ring is a local complete intersection. -/
@[ega "IV 19.3.1" "more general"]
theorem isLocalCompleteIntersectionRing_of_isRegularRing (A : Type u) [CommRing A]
    [IsRegularRing A] : IsLocalCompleteIntersectionRing A := by
  intro p hp
  exact isCompleteIntersectionRing_of_isRegularLocalRing (Localization.AtPrime p)

end LocalCompleteIntersection

end
